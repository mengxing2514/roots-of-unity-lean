module

public import UnityRelations.RelationAxes
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Coefficient extraction across disjoint prime axes in the true cyclotomic
field. Both decoding directions are proved using the short integral basis,
rather than an axiomatized tensor independence hypothesis. -/

namespace Unity.CyclotomicProduct

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  (n : P → ℕ) (m : Q → ℕ)

def join (v : Digits n × Digits m) : Digits (Sum.elim n m)
  | .inl p => v.1 p
  | .inr q => v.2 q

def joinBasis (v : BasisDigits n × BasisDigits m) : BasisDigits (Sum.elim n m)
  | .inl p => v.1 p
  | .inr q => v.2 q

def joined : Digits n × Digits m ≃ Digits (Sum.elim n m) where
  toFun := join n m
  invFun t := (fun p => t (.inl p), fun q => t (.inr q))
  left_inv _ := rfl
  right_inv t := by funext p; cases p <;> rfl

def split (c : Digits n → Digits m → ℤ) : Digits (Sum.elim n m) → ℤ :=
  fun t => c (fun p => t (.inl p)) (fun q => t (.inr q))

omit [DecidableEq P] [DecidableEq Q] in
theorem value_join (v : Digits n × Digits m) :
    PrimeCycle.value (Sum.elim n m) (join n m v) = PrimeCycle.value n v.1 * PrimeCycle.value m v.2 := by
  exact Fintype.prod_sum_type _

omit [DecidableEq P] [DecidableEq Q] in
theorem coeff_join (v : Digits n × Digits m) (b : BasisDigits n × BasisDigits m) :
    coeff (Sum.elim n m) (join n m v) (joinBasis n m b) =
      coeff n v.1 b.1 * coeff m v.2 b.2 := by
  exact Fintype.prod_sum_type _

theorem total_split (c : Digits n → Digits m → ℤ) :
    PrimeCycle.total (Sum.elim n m) (split n m c) =
    ∑ t, ∑ u, (c t u : ℂ) * (PrimeCycle.value n t * PrimeCycle.value m u) := by
  unfold PrimeCycle.total
  rw [← (joined n m).sum_comp (fun t => (split n m c t : ℂ) * PrimeCycle.value (Sum.elim n m) t),
    Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by
    change (c t u : ℂ) * PrimeCycle.value (Sum.elim n m) (join n m (t,u)) = _
    rw [value_join]

theorem canonical_split (c : Digits n → Digits m → ℤ) (b : BasisDigits n × BasisDigits m) :
    canonical (Sum.elim n m) (split n m c) (joinBasis n m b) =
      ∑ u, canonical n (fun t => c t u) b.1 * coeff m u b.2 := by
  unfold canonical
  rw [← (joined n m).sum_comp
      (fun t => split n m c t * coeff (Sum.elim n m) t (joinBasis n m b)),
    Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  apply sum_congr rfl
  intro t _
  change c t u * coeff (Sum.elim n m) (join n m (t,u)) (joinBasis n m b) = _
  rw [coeff_join, mul_assoc]

/-- Any integer functional on the short low-axis coordinates sends a true
joint relation to a true high-axis relation. -/
theorem tested_relation (c : Digits n → Digits m → ℤ) (L : BasisDigits n → ℤ)
    (hp : ∀ p, (Sum.elim n m p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (Sum.elim n m p + 1).Coprime (Sum.elim n m q + 1))
    (hz : ∑ t, ∑ u, (c t u : ℂ) * (PrimeCycle.value n t * PrimeCycle.value m u) = 0) :
    PrimeCycle.total m (fun u => ∑ b, L b * canonical n (fun t => c t u) b) = 0 := by
  have hm : ∀ q, (m q + 1).Prime := fun q => hp (.inr q)
  have hco' : ∀ p q, p ≠ q → (m p + 1).Coprime (m q + 1) :=
    fun p q h => hco (.inr p) (.inr q) (Sum.inr_injective.ne h)
  apply (CyclotomicRank.total_eq_zero_iff m hm hco' _).mpr
  have hh := (CyclotomicRank.total_eq_zero_iff (Sum.elim n m) hp hco _).mp
    ((total_split n m c).trans hz)
  funext b
  unfold canonical
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  simp_rw [mul_assoc]
  rw [← mul_sum]
  have hd := congrFun hh (joinBasis n m (a,b))
  rw [canonical_split] at hd
  dsimp only [Prod.fst, Prod.snd] at hd
  change (∑ u, (∑ t, c t u * coeff n t a) * coeff m u b) = 0 at hd
  rw [hd, mul_zero]

/-- A left restriction spanned by independent roots cannot cancel against
a different left root. This is the product-colouring independence step. -/
theorem independent_left (c : Digits n → Digits m → ℤ) (S : Set (Digits n))
    (hS : LinearIndepOn ℚ (PrimeCycle.value n) S)
    (hc : ∀ t u, t ∉ S → c t u = 0)
    (hp : ∀ p, (Sum.elim n m p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (Sum.elim n m p + 1).Coprime (Sum.elim n m q + 1))
    (hz : ∑ t, ∑ u, (c t u : ℂ) * (PrimeCycle.value n t * PrimeCycle.value m u) = 0) :
    ∀ t, PrimeCycle.total m (c t) = 0 := by
  have hm : ∀ q, (m q + 1).Prime := fun q => hp (.inr q)
  have hco' : ∀ p q, p ≠ q → (m p + 1).Coprime (m q + 1) :=
    fun p q h => hco (.inr p) (.inr q) (Sum.inr_injective.ne h)
  have hnpos (p : P) : 0 < n p := by have := (hp (.inl p)).two_le; simp at this; omega
  have hh := (CyclotomicRank.total_eq_zero_iff (Sum.elim n m) hp hco _).mp
    ((total_split n m c).trans hz)
  have he (b : BasisDigits m) : PrimeCycle.total n (fun t => canonical m (c t) b) = 0 := by
    rw [PrimeCycle.total_expand n hnpos]
    apply sum_eq_zero
    intro a _
    suffices hh' : canonical n (fun t => canonical m (c t) b) a = 0 by simp [hh']
    have h := congrFun hh (joinBasis n m (a,b))
    rw [canonical_split] at h
    change canonical n (fun t => ∑ u, c t u * coeff m u b) a = 0
    change (∑ u, (∑ t, c t u * coeff n t a) * coeff m u b) = 0 at h
    unfold canonical
    simp_rw [sum_mul] at h ⊢
    rw [sum_comm]
    convert h using 1
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro t _
    ring
  intro t
  by_cases ht : t ∈ S
  · apply (CyclotomicRank.total_eq_zero_iff m hm hco' _).mpr
    funext b
    let f (t : Digits n) : ℚ := canonical m (c t) b
    have hf (u : Digits n) (hu : u ∉ S) : f u = 0 := by simp [f, canonical, hc u _ hu]
    let := Fintype.ofFinite S
    have hz' : ∑ u : S, f u • PrimeCycle.value n u = 0 := by
      have H := he b
      unfold PrimeCycle.total at H
      have H' : ∑ u, f u • PrimeCycle.value n u = 0 := by
        simpa [f, Algebra.smul_def] using H
      rw [← sum_filter_of_ne (p := (· ∈ S)) (fun u _ h => by
        by_contra h'
        exact h (by simp [hf u h']))] at H'
      exact (Finset.sum_subtype _ (by simp) _).symm.trans H'
    have h : f t = 0 := Fintype.linearIndependent_iff.mp hS (fun u : S => f u) hz' ⟨t, ht⟩
    change canonical m (c t) b = 0
    change (canonical m (c t) b : ℚ) = 0 at h
    exact_mod_cast h
  · simp [PrimeCycle.total, hc t _ ht]

end
end Unity.CyclotomicProduct
