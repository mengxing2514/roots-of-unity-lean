module

public import UnityRelations.LeafHeavyDefs
import Mathlib.Tactic.Linarith

/-! Splitting rows according to the multiplicity of the root. -/

@[expose] public section
noncomputable section
namespace Unity.LeafHeavy
open Unity.MiddleScan Finset
open scoped Classical

variable {ι : Type*} {M : Row} {P H d m : ℕ}

theorem mult_eq (M : Row) (x : ℂ) : mult M x = (fibre M x).card := by
  rw [mult, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  rfl

theorem mult_pos {x : ℂ} : 0 < mult M x ↔ x ∈ M.map Prod.fst :=
  Multiset.count_pos

theorem coeff_zero {x : ℂ} (h : mult M x = 0) : coeff M x = 0 := by
  rw [mult_eq] at h
  simp [coeff, Multiset.card_eq_zero.mp h]

theorem coeff_bound (x : ℂ) (hM : ∀ z ∈ M, z.2.natAbs ≤ H) :
    (coeff M x).natAbs ≤ H * mult M x := by
  rw [mult_eq]
  have h (N : Row) (hN : ∀ z ∈ N, z.2.natAbs ≤ H) :
      ((N.map Prod.snd).sum).natAbs ≤ H * N.card := by
    induction N using Multiset.induction_on with
    | empty => simp
    | @cons z N ih =>
      have h₁ := hN z (Multiset.mem_cons_self z N)
      have h₂ := ih (fun v hv => hN v (Multiset.mem_cons_of_mem hv))
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_add, Nat.mul_one]
      exact (Int.natAbs_add_le _ _).trans (by omega)
  exact h _ (fun z hz => hM z (Multiset.mem_filter.mp hz).1)

theorem split (P : ℕ) (L : ι → Row) (i : ι) :
    heavy P L i + light P L i = L i := Multiset.filter_add_not _ _

theorem split_value (P : ℕ) (L : ι → Row) (i : ι) :
    value (heavy P L i) + value (light P L i) = value (L i) := by
  unfold value
  rw [← Multiset.sum_add, ← Multiset.map_add, split]

theorem light_le (P : ℕ) (L : ι → Row) (i : ι) : light P L i ≤ L i :=
  Multiset.filter_le _ _

theorem heavy_le (P : ℕ) (L : ι → Row) (i : ι) : heavy P L i ≤ L i :=
  Multiset.filter_le _ _

private theorem mult_filter (M : Row) (p : ℂ → Prop) [DecidablePred p] (x : ℂ) :
    mult (M.filter fun z => p z.1) x = if p x then mult M x else 0 := by
  rw [mult_eq, mult_eq]
  unfold fibre
  rw [Multiset.filter_comm]
  by_cases hx : p x
  · rw [ite_eq_left hx, Multiset.filter_eq_self.mpr]
    intro z hz
    exact (Multiset.mem_filter.mp hz).2 ▸ hx
  · rw [ite_eq_right hx, Multiset.filter_eq_nil.mpr, Multiset.card_zero]
    intro z hz
    exact (Multiset.mem_filter.mp hz).2 ▸ hx

theorem light_count (P : ℕ) (L : ι → Row) (i : ι) (x : ℂ) :
    mult (light P L i) x ≤ P ^ 2 := by
  unfold light
  rw [mult_filter _ (fun y => ¬P ^ 2 < mult (L i) y)]
  split <;> omega

theorem heavy_count (P : ℕ) (L : ι → Row) (i : ι) (x : ℂ)
    (hx : 0 < mult (heavy P L i) x) :
    P ^ 2 < mult (heavy P L i) x ∧ mult (heavy P L i) x = mult (L i) x := by
  unfold heavy at *
  rw [mult_filter _ (fun y => P ^ 2 < mult (L i) y)] at hx ⊢
  split_ifs at hx ⊢ <;> omega

theorem mem_row {x : ℂ} {k : ℕ} {b : ℤ} :
    (x,k,b) ∈ recordRow M ↔ 0 < mult M x ∧ mult M x = k ∧ coeff M x = b := by
  simp only [recordRow, mem_image, Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, hm, hc⟩
    exact ⟨mult_pos.mpr hy, hm, hc⟩
  · rintro ⟨hy, hm, hc⟩
    exact ⟨_, mult_pos.mp hy, rfl, hm, hc⟩

theorem row_mass (M : Row) : ∑ a ∈ recordRow M, a.2.1 = M.card := by
  rw [recordRow, sum_image (by
    intro x _ y _ h
    exact congrArg Prod.fst h)]
  exact (Multiset.sum_count_eq_card (m := M.map Prod.fst)
    (fun _ h => Multiset.mem_toFinset.mpr h)).trans (Multiset.card_map _ _)

variable [Fintype ι] {L : ι → Row}

theorem mem_record {i : ι} {x : ℂ} {k : ℕ} {b : ℤ} :
    (⟨i, (x,k,b)⟩ : Entry ι) ∈ R P L ↔ 0 < mult (heavy P L i) x ∧
      mult (heavy P L i) x = k ∧ coeff (heavy P L i) x = b := by
  rw [R, mem_sigma, mem_row, and_iff_right (mem_univ i)]

theorem record_mass (h : Valid d H m L) (P : ℕ) :
    ∑ a ∈ R P L, a.2.2.1 ≤ m := by
  rw [R, Finset.sum_sigma, ← h.total]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (row_mass _).le.trans (Multiset.card_le_card (heavy_le _ _ _))

end Unity.LeafHeavy
end
