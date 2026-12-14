module

public import UnityRelations.MiddleRoutes

@[expose] public section

noncomputable section
namespace Unity.MiddleBranch

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis Unity.MiddleRoutes
open scoped Classical

variable {α τ : Type} {p m d H k : ℕ} [NeZero p] {u : Fin p → ℂ} {L : α → τ → Row}

abbrev A₁ (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α) (t : τ) := (S w t).A
abbrev B₁ (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α) (t : τ) := (S w t).B
abbrev R (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α) (t : τ) :=
  restore u (S w t).T

variable {X : Fin p → Row}

theorem sub_A (S : Scan u X) (i : Fin p) : S.A i ≤ X i := by
  rw [S.split i]
  exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _)

theorem sub_B (S : Scan u X) (j : Fin p) : S.B j ≤ X (S.e j) := by
  rw [S.split (S.e j)]
  exact (single_le_sum (s := univ.filter (fun l => S.e l = S.e j)) (f := S.B) (fun _ _ => Multiset.zero_le _)
    (mem_filter.mpr ⟨mem_univ j,rfl⟩)).trans (Multiset.le_add_left _ _)

theorem sub_T (S : Scan u X) (i : Fin p) : S.T i ≤ X i := by
  rw [S.split i]
  exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)

/-- Retired letters are restored with their original root and coefficient. -/
theorem retired_mem (hc : p.Coprime (m*d)) {M : Row}
    (S : Scan u (rows m d u M)) (h : ∀ x ∈ M, x.1 ^ (p*m*d) = 1)
    {x : Letter} (hx : x ∈ restore u S.T) : x ∈ M := by
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hi
  obtain ⟨z,hz,he,rfl⟩ := mem_rows.mp (Multiset.mem_of_le (sub_T S i) hy)
  have hpow : z.1 ^ (p*(m*d)) = 1 := by rw [← Nat.mul_assoc]; exact h z hz
  simp only [digit, ← he, proj_mul_proj hc hpow, Prod.mk.eta]
  exact hz

theorem valid_retired (hc : p.Coprime (m*d)) (S : ∀ w t, Scan u (rows m d u (L w t)))
    (w : α) (hL : ∀ t, ∀ z ∈ L w t,
       z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H) (t : τ) :
    ∀ z ∈ R S w t, z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H :=
  fun z hz => hL t z (retired_mem hc (S w t) (fun x hx => (hL t x hx).1) hz)

omit [NeZero p] in
theorem valid_letter (hc : p.Coprime (m*d)) {M : Row}
    (hL : ∀ z ∈ M, z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H)
    (u : Fin p → ℂ) (j : Fin p) {z : Letter} (hz : z ∈ rows m d u M j) :
    z.1 ^ (m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H := by
  refine ⟨rows_pow hc (fun x hx => (hL x hx).1) u j z hz,?_⟩
  obtain ⟨x,hx,_,rfl⟩ := mem_rows.mp hz
  exact (hL x hx).2

end Unity.MiddleBranch
end
