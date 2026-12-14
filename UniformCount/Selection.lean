import UniformCount.Rotation
import UniformCount.ProductAverage
import UniformCount.Decision

/-!
For fixed row data, a cell of the prefix experiment is a function ψ : I → C,
and the rotations are a function ω : I → G. The candidates s and the
unrotated values v may depend on ψ, but are fixed before ω is drawn.
The actual list in each cell may depend arbitrarily on all rotations.
-/

open Finset

namespace UniformCount
namespace Packing

noncomputable section

variable {ι I C G : Type} [DecidableEq I] [DecidableEq C]

def neighbours [Fintype I] (ψ : I → C) (a : I) : Finset I :=
  univ.filter (fun b => b ≠ a ∧ ψ b = ψ a)

def outside (s : Finset ι) (row : ι → I) (ψ : I → C) (a : I) : Finset ι :=
  s.filter (fun i => row i ≠ a ∧ ψ (row i) = ψ a)

def rotated [Group G] (ρ : G →* ℂ) (row : ι → I) (v : ι → ℂ) (ω : I → G) (i : ι) : ℂ :=
  ρ (ω (row i)) * v i

def background (s : Finset ι) (row : ι → I) (ψ : I → C) (val : ι → ℂ) (i : ι) : Multiset ℂ :=
  bag (outside s row ψ (row i)) val

def loss (F : BitScore) (s : Finset ι) (row : ι → I) (ψ : I → C)
    (val : ι → ℂ) (i : ι) : ℝ :=
  1 - F.delta (val i) (background s row ψ val i)

theorem size_outside [Fintype I] {s : Finset ι} {row : ι → I} {k : ℕ}
    (hk : ∀ a, (s.filter (fun i => row i = a)).card ≤ k) (ψ : I → C) (a : I) :
    (outside s row ψ a).card ≤ (neighbours ψ a).card * k := by
  let T := outside s row ψ a
  have hh : ∀ i ∈ T, row i ∈ neighbours ψ a := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  calc
    T.card = ∑ i ∈ T, 1 := card_eq_sum_ones T
    _ = ∑ b ∈ neighbours ψ a, ∑ i ∈ T with row i = b, 1 :=
      (sum_fiberwise_of_maps_to hh (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _b ∈ neighbours ψ a, k := by
      apply sum_le_sum
      intro b _
      rw [← card_eq_sum_ones]
      exact (card_le_card (filter_subset_filter _ (filter_subset _ s))).trans (hk b)
    _ = (neighbours ψ a).card * k := by simp

theorem bg_fixed [Group G] (s : Finset ι) (row : ι → I) (ψ : I → C)
    (ρ : G →* ℂ) (v : ι → ℂ) (ω : I → G) (i : ι) (g : G) :
    background s row ψ (rotated ρ row v (Function.update ω (row i) g)) i =
      background s row ψ (rotated ρ row v ω) i := by
  apply Multiset.map_congr rfl
  intro j hj
  rw [Finset.mem_val] at hj
  have hne : row j ≠ row i := (mem_filter.mp hj).2.1
  exact congrArg (fun x => ρ x * v j) (Function.update_of_ne hne g ω)

theorem other_side_le (s : Finset ι) (row : ι → I) (ψ : I → C)
    (val : ι → ℂ) (color : I → Bool) (c : C) (l : List ι)
    (hl : l.Nodup) (hs : ∀ i ∈ l, i ∈ s ∧ ψ (row i) = c) :
    ∀ i ∈ l, Multiset.ofList ((l.filter (fun j => color (row j) != color (row i))).map val) ≤
      background s row ψ val i := by
  intro i hi
  rw [← Multiset.map_coe]
  apply Multiset.map_le_map
  refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr (hl.filter _))).mpr ?_
  intro j hj
  change j ∈ l.filter (fun j => color (row j) != color (row i)) at hj
  obtain ⟨hj, hdiff⟩ := List.mem_filter.mp hj
  rw [Finset.mem_val]
  refine mem_filter.mpr ⟨(hs j hj).1, ?_, (hs j hj).2.trans (hs i hi).2.symm⟩
  intro heq
  simp [heq] at hdiff

theorem mistakes_node (F : BitScore) (s : Finset ι) (row : ι → I) (ψ : I → C)
    (val : ι → ℂ) (color : I → Bool) (c : C) (l : List ι)
    (hl : l.Nodup) (hs : ∀ i ∈ l, i ∈ s ∧ ψ (row i) = c) :
    (F.mistakes val (color ∘ row) l : ℝ) ≤
      2 * F.H (Multiset.ofList (l.map val)) +
        ∑ i ∈ s with ψ (row i) = c, loss F s row ψ val i := by
  classical
  refine (F.decision_bound val (color ∘ row) (background s row ψ val) l
    (other_side_le s row ψ val color c l hl hs)).trans ?_
  apply add_le_add le_rfl
  change (l.map (loss F s row ψ val)).sum ≤ _
  rw [← List.sum_toFinset _ hl]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_filter.mpr (hs i (List.mem_toFinset.mp hi))
  · intro i _ _
    exact sub_nonneg.mpr (F.delta_le_one _ _)

theorem mistakes_pointwise [Fintype C] (F : BitScore) (s : Finset ι)
    (row : ι → I) (ψ : I → C) (val : ι → ℂ) (color : I → Bool) (l : C → List ι)
    (hl : ∀ c, (l c).Nodup) (hs : ∀ c i, i ∈ l c → i ∈ s ∧ ψ (row i) = c) :
    (∑ c, (F.mistakes val (color ∘ row) (l c) : ℝ)) ≤
      2 * (∑ c, F.H (Multiset.ofList ((l c).map val))) +
        ∑ i ∈ s, loss F s row ψ val i := by
  calc
    _ ≤ ∑ c, (2 * F.H (Multiset.ofList ((l c).map val)) +
        ∑ i ∈ s with ψ (row i) = c, loss F s row ψ val i) :=
      sum_le_sum (fun c _ => mistakes_node F s row ψ val color c (l c) (hl c) (hs c))
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, Finset.sum_fiberwise s (fun i => ψ (row i))]

end
end Packing
end UniformCount
