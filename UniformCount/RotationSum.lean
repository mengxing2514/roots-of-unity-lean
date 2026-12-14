import UniformCount.Selection
import UniformCount.MeanCell

open Finset
open scoped Classical
noncomputable section

namespace UniformCount
namespace Packing

variable {ι I C G : Type} [DecidableEq I] [DecidableEq C] [Fintype I] [Group G] [Fintype G]
variable (F : BitScore) (ρ : G →* ℂ) (hρ : ∀ g, ρ g ≠ 0)
  (S : Finset G) (hS : IndependentSums S ρ) (hs : 0 < S.card)
  (s : Finset ι) (row : ι → I) (v : ι → ℂ) (ψ : I → C) (k : ℕ)
  (hk : ∀ a, (s.filter (fun i => row i = a)).card ≤ k)

include hρ hS hs hk in
theorem mean_loss_le (i : ι) (hvi : v i ≠ 0) :
    mean univ (fun ω : I → G => loss F s row ψ (rotated ρ row v ω) i) ≤
      (neighbours ψ (row i)).card * (k : ℝ) / (S.card : ℝ) := by
  have hsize : (0 : ℝ) < S.card := by exact_mod_cast hs
  unfold mean
  rw [card_univ, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card (I → G) : ℝ)]
  apply sum_update_coordinate_le (row i)
  intro ω
  let B := background s row ψ (rotated ρ row v ω) i
  have hs' : F.H B ≤ (neighbours ψ (row i)).card * (k : ℝ) := by
    refine (F.le_card _).trans ?_
    dsimp only [B, background, bag]
    rw [Multiset.card_map, Finset.card_val]
    exact_mod_cast size_outside hk ψ (row i)
  have ht := F.rotation_bound ρ hρ S hS (v i) hvi B
  refine le_trans ?_ (le_trans (b := (Fintype.card G : ℝ) * (F.H B / S.card))
     le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs' hsize.le) (by positivity)))
  rw [← mul_div_assoc, le_div_iff₀ hsize, mul_comm]
  refine le_trans (le_of_eq ?_) ht
  apply congrArg ((S.card : ℝ) * ·)
  apply sum_congr rfl
  intro g _
  unfold loss
  rw [bg_fixed, show rotated ρ row v (Function.update ω (row i) g) i =
    ρ g * v i by simp [rotated]]

include hρ hS hs hk in
theorem mean_loss_all_le (hv : ∀ i ∈ s, v i ≠ 0) :
    mean univ (fun ω : I → G => ∑ i ∈ s, loss F s row ψ (rotated ρ row v ω) i) ≤
      ((k : ℝ)^2 / S.card) * ∑ a : I, ((neighbours ψ a).card : ℝ) := by
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hs
  rw [mean_sum, ← Finset.sum_fiberwise s row, mul_sum]
  refine sum_le_sum (fun a _ => ?_)
  calc
    _ ≤ ∑ _i ∈ s with row _i = a, (neighbours ψ a).card * (k : ℝ) / S.card := by
      refine sum_le_sum (fun i hi => ?_)
      simpa only [(mem_filter.mp hi).2] using
        (mean_loss_le F ρ hρ S hS hs s row v ψ k hk i (hv i (mem_filter.mp hi).1))
    _ = ((s.filter (fun i => row i = a)).card : ℝ) *
        ((neighbours ψ a).card * (k : ℝ) / S.card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * ((neighbours ψ a).card * (k : ℝ) / S.card) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk a) (by positivity)
    _ = _ := by ring

variable [Fintype C] [Nonempty C]

/- The order and membership of the chosen lists can see all rotations.
Only the encompassing sets s ψ and the unrotated weights must be fixed first. -/
include hρ hS hs in
theorem mean_excess_le (row : ι → I) (s : (I → C) → Finset ι)
    (v : (I → C) → ι → ℂ) (k : ℕ)
    (hk : ∀ ψ a, ((s ψ).filter (fun i => row i = a)).card ≤ k)
    (hv : ∀ ψ, ∀ i ∈ s ψ, v ψ i ≠ 0)
    (color : (I → C) → (I → G) → I → Bool)
    (l : (I → C) → (I → G) → C → List ι)
    (hl : ∀ ψ ω c, (l ψ ω c).Nodup)
    (hsub : ∀ ψ ω c i, i ∈ l ψ ω c → i ∈ s ψ ∧ ψ (row i) = c) :
    mean univ (fun ψ : I → C => mean univ (fun ω : I → G =>
       (∑ c, (F.mistakes (rotated ρ row (v ψ) ω) (color ψ ω ∘ row) (l ψ ω c) : ℝ)) -
       2 * ∑ c, F.H (Multiset.ofList ((l ψ ω c).map (rotated ρ row (v ψ) ω))))) ≤
       ((k : ℝ)^2 / S.card) * ((Fintype.card I : ℝ) *
          ((Fintype.card I : ℝ) - 1) / Fintype.card C) := by
  let D (ψ : I → C) := ∑ a : I, ((neighbours ψ a).card : ℝ)
  have hD : mean univ D = (Fintype.card I : ℝ) *
          ((Fintype.card I : ℝ) - 1) / Fintype.card C := by
    unfold mean D neighbours
    rw [sum_collision_count_eq I C, card_univ, mul_div_cancel_left₀ _ (by positivity)]
  rw [← hD, ← mean_const_mul]
  apply mean_mono
  intro ψ _
  refine le_trans ?_ (mean_loss_all_le F ρ hρ S hS hs (s ψ) row (v ψ) ψ k (hk ψ) (hv ψ))
  apply mean_mono
  intro ω _
  exact sub_le_iff_le_add'.mpr (mistakes_pointwise F (s ψ) row ψ
    (rotated ρ row (v ψ) ω) (color ψ ω) (l ψ ω) (hl ψ ω) (hsub ψ ω))

end Packing
end UniformCount
