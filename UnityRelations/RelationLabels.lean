module

public import UnityRelations.LabelForcing
public import UnityRelations.ColourTransfer
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! From incidence counts for minimal bounded-height supports to the
precise label property used by the cyclotomic colour transfer. -/

namespace Unity.RelationLabels

open Finset
open scoped BigOperators Classical
noncomputable section

variable {G V : Type*} [AddCommGroup V] [Module ℚ V]

def edges (H : ℕ) (v : G → V) : Set (Finset G) :=
  {S | S.Nonempty ∧ ∃ c : G → ℤ,
    (∀ g ∈ S, c g ≠ 0 ∧ |c g| ≤ (H : ℤ)) ∧
    (∑ g ∈ S, (c g : ℚ) • v g) = 0 ∧
    ∀ T ⊂ S, T.Nonempty → (∑ g ∈ T, (c g : ℚ) • v g) ≠ 0}

private theorem contains_minimal [Fintype G] {M : ℕ} {v : G → V}
    (b : G → ℤ) (hb : ∀ g, |b g| ≤ (M : ℤ))
    (hz : ∑ g, (b g : ℚ) • v g = 0) (hne : ∃ g, b g ≠ 0) :
    ∃ S ∈ edges M v, ∀ g ∈ S, b g ≠ 0 := by
  classical
  let U := univ.filter (fun g => b g ≠ 0)
  have hU : U.Nonempty := by
    obtain ⟨g, hg⟩ := hne
    exact ⟨g, by simp [U, hg]⟩
  have he : (∑ g ∈ U, (b g : ℚ) • v g) = 0 := by
    rw [← hz]
    apply sum_subset (filter_subset _ _)
    intro g _ hg
    have hh : b g = 0 := by simpa [U] using hg
    simp [hh]
  let F := U.powerset.filter
    (fun S => S.Nonempty ∧ (∑ g ∈ S, (b g : ℚ) • v g) = 0)
  have hF : F.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hU, he⟩⟩
  obtain ⟨S, hS, hm⟩ := exists_min_image F card hF
  have hSU : S ⊆ U := mem_powerset.mp (mem_filter.mp hS).1
  have hSn := (mem_filter.mp hS).2.1
  have hSz := (mem_filter.mp hS).2.2
  have hSup (g : G) (hg : g ∈ S) : b g ≠ 0 := (mem_filter.mp (hSU hg)).2
  refine ⟨S, ⟨hSn, b, (fun g hg => ⟨hSup g hg, hb g⟩), hSz, ?_⟩, hSup⟩
  intro T hT hTn hTz
  have hTF : T ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (hT.subset.trans hSU), hTn, hTz⟩
  exact ((card_lt_card hT).not_ge) (hm T hTF)

theorem hits_of_full [Fintype G] {M q : ℕ} {v : G → V} {label : G → Fin q}
    (h : ∀ e ∈ edges M v, LabelForcing.Full label e) :
    ColourTransfer.Hits M v label := by
  intro b hb hz hne t
  obtain ⟨e, he, hs⟩ := contains_minimal b hb hz hne
  obtain ⟨g, hg, hgt⟩ := h e he t
  exact ⟨g, hgt, hs g hg⟩

theorem hits_of_budget [Fintype G] {M q : ℕ} {v : G → V} {r : ℝ}
    (hq : 0 < q) (hr : 0 < r) (h : LabelForcing.Budget (edges M v) q r) :
    ∃ label : G → Fin q, ColourTransfer.Hits M v label := by
  obtain ⟨label, hl⟩ := LabelForcing.exists_labels (edges M v) hq hr
    (fun _ he => he.1) h
  exact ⟨label, hits_of_full hl⟩

section Geometric

variable {E : Set (Finset G)} {q L : ℕ} {r A : ℝ}

/-- Exponential incidence bound, uniformly on the finite test sets.
For an infinite hypergraph this avoids choosing a global enumeration. -/
def IncidenceBound (E : Set (Finset G)) (A : ℝ) : Prop :=
  ∀ S : Finset G, ∀ v ∈ S, ∀ j : ℕ,
    (((LabelForcing.incident E S v).filter (fun e => e.card = j)).card : ℝ) ≤ A ^ j

private theorem weight_eq (hr : 0 < r) (j : ℕ) (hj : 0 < j) :
    (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ j / r ^ (j - 1) =
      (q : ℝ) * r * (((q - 1 : ℕ) : ℝ) / r) ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [div_pow, pow_succ r]
  simp only [Nat.succ_sub_one]
  field_simp

/-- A closed-form geometric-series budget replacing the numerical part
of the asymmetric local lemma. -/
theorem budget_of_incidence (hA : 0 ≤ A) (hr : 0 < r) {theta : ℝ}
    (ht : theta = A * (((q - 1 : ℕ) : ℝ) / r)) (ht1 : theta < 1)
    (hL : 0 < L) (hsize : ∀ e ∈ E, L ≤ e.card)
    (hinc : IncidenceBound E A)
    (hcost : (q : ℝ) * r * theta ^ L / (1 - theta) ≤ q - r) :
    LabelForcing.Budget E q r := by
  classical
  intro S v hv
  let I := LabelForcing.incident E S v
  let D := I.image card
  let w (j : ℕ) := (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ j / r ^ (j - 1)
  have hs (j : ℕ) (hj : j ∈ D) : L ≤ j := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hj
    exact hsize e ((mem_filter.mp he).2.1)
  have ht0 : 0 ≤ theta := by rw [ht]; positivity
  have hterm (j : ℕ) (hj : j ∈ D) :
      (∑ e ∈ I with e.card = j, w e.card) ≤ (q : ℝ) * r * theta ^ j := by
    have hw : (∑ e ∈ I with e.card = j, w e.card) =
        (((I.filter (fun e => e.card = j)).card : ℝ)) * w j := by
      calc
        _ = ∑ _e ∈ I with _e.card = j, w j := by
          apply sum_congr rfl
          intro e he
          rw [(mem_filter.mp he).2]
        _ = _ := by simp [sum_const, nsmul_eq_mul]
    rw [hw]
    calc
      _ ≤ A ^ j * w j := mul_le_mul_of_nonneg_right (hinc S v hv j) (by dsimp [w]; positivity)
      _ = _ := by
        dsimp [w]
        rw [ht, weight_eq hr j (hL.trans_le (hs j hj)), mul_pow]
        ring
  have heq : (∑ e ∈ I, w e.card) = ∑ j ∈ D, ∑ e ∈ I with e.card = j, w e.card := by
    symm
    apply sum_fiberwise_of_maps_to
    intro e he
    exact mem_image.mpr ⟨e, he, rfl⟩
  have htail : (∑ j ∈ D, (q : ℝ) * r * theta ^ j) ≤
      (q : ℝ) * r * theta ^ L / (1 - theta) := by
    let J := D.image (fun j => j - L)
    have hshift : (∑ j ∈ D, (q : ℝ) * r * theta ^ j) =
        ∑ j ∈ J, ((q : ℝ) * r * theta ^ L) * theta ^ j := by
      rw [show J = _ from rfl, sum_image (show Set.InjOn (fun j : ℕ => j - L) ↑D from by
        intro i hi j hj he
        change i - L = j - L at he
        have h₁ := hs i hi
        have h₂ := hs j hj
        omega)]
      apply sum_congr rfl
      intro j hj
      rw [mul_assoc ((q : ℝ) * r), ← pow_add, Nat.add_sub_of_le (hs j hj)]
    rw [hshift, ← mul_sum]
    have hgeom := hasSum_geometric_of_lt_one ht0 ht1
    have hg : ∑ j ∈ J, theta ^ j ≤ (1 - theta)⁻¹ := by
      rw [← hgeom.tsum_eq]
      exact hgeom.summable.sum_le_tsum J (fun j _ => pow_nonneg ht0 j)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  change (∑ e ∈ I, w e.card) ≤ q - r
  rw [heq]
  exact (sum_le_sum hterm).trans (htail.trans hcost)

end Geometric
end
end Unity.RelationLabels
