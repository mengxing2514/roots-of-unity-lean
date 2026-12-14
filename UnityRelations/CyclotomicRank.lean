module

public import UnityRelations.PrimeCycle
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! The shortened tensor basis is independent over the rationals.
Dimension counting uses the irreducible cyclotomic polynomial, without
importing a tower of compositum or disjoint-extension lemmas. -/

namespace Unity.CyclotomicRank

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

def order : ℕ := ∏ p, (n p + 1)

omit [DecidableEq P] in
theorem order_pos : 0 < order n := prod_pos fun _ _ => Nat.succ_pos _

theorem order_eq_card : order n = Fintype.card (Digits n) := by
  simp [order, Digits, Fintype.card_pi]

omit [DecidableEq P] in
theorem value_order (t : Digits n) : PrimeCycle.value n t ^ order n = 1 := by
  rw [PrimeCycle.value, ← prod_pow]
  apply prod_eq_one
  intro p hp
  rw [← pow_mul]
  exact ((PrimeCycle.phase_primitive n p).pow_eq_one_iff_dvd _).mpr
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => n q + 1) hp) _)

private def groupValue (t : Digits n) : rootsOfUnity (order n) ℂ :=
  ⟨Units.mk0 (PrimeCycle.value n t) ((PrimeCycle.root n t).property.ne_zero),
    (mem_rootsOfUnity' _ _).mpr (value_order n t)⟩

theorem value_surj_on (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))
    {z : ℂ} (hz : z ^ order n = 1) : ∃ t, PrimeCycle.value n t = z := by
  have : NeZero (order n) := ⟨(order_pos n).ne'⟩
  let := Fintype.ofFinite (rootsOfUnity (order n) ℂ)
  have hcard : Fintype.card (Digits n) = Fintype.card (rootsOfUnity (order n) ℂ) := by
    rw [← order_eq_card n, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
  have hi : Function.Injective (groupValue n) :=
    fun a b h => PrimeCycle.value_injective n hco (congrArg (fun x => (x.val : ℂ)) h)
  have hs := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hcard⟩).2
  have hne : z ≠ 0 := (show RootColour.IsRoot z from ⟨order n, order_pos n, hz⟩).ne_zero
  let zz : rootsOfUnity (order n) ℂ :=
    ⟨Units.mk0 z hne, (mem_rootsOfUnity' _ _).mpr hz⟩
  obtain ⟨t, ht⟩ := hs zz
  exact ⟨t, congrArg (fun x => (x.val : ℂ)) ht⟩

omit [Fintype P] in
private theorem totient_finset (hprime : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) (S : Finset P) :
    (∏ p ∈ S, (n p + 1)).totient = ∏ p ∈ S, n p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hC : (n p + 1).Coprime (∏ q ∈ S, (n q + 1)) :=
      Nat.coprime_prod_right_iff.mpr fun q hq => hco p q (fun h => hp (h ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hC, ih, Nat.totient_prime (hprime p)]
    simp

theorem totient_order (hprime : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) :
    (order n).totient = Fintype.card (BasisDigits n) := by
  simp only [order, BasisDigits, Fintype.card_pi, Fintype.card_fin]
  exact totient_finset n hprime hco univ

/-- The actual primitive complex phases with one digit removed on
each axis are linearly independent over the rationals. -/
theorem short_independent (hprime : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) :
    LinearIndependent ℚ (fun b : BasisDigits n => PrimeCycle.value n (short n b)) := by
  let M := order n
  have hM : 0 < M := order_pos n
  have : NeZero (M : ℚ) := ⟨by exact_mod_cast hM.ne'⟩
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hdeg : (minpoly ℚ z).natDegree = M.totient := by
    rw [← hz.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hM),
      Polynomial.natDegree_cyclotomic]
  let v (i : Fin M.totient) := z ^ i.val
  have hli : LinearIndependent ℚ v :=
    (linearIndependent_pow (K := ℚ) z).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  let W := Submodule.span ℚ (Set.range (fun b : BasisDigits n => PrimeCycle.value n (short n b)))
  have hspan : Submodule.span ℚ (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : (v i) ^ order n = 1 := by
      change (z ^ i.val) ^ M = 1
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    obtain ⟨t, ht⟩ := value_surj_on n hco hi
    have hn (p : P) : 0 < n p := by
      have := (hprime p).two_le
      omega
    rw [← ht, PrimeCycle.value_expand n hn t]
    exact Submodule.sum_mem W (fun b _ => by
      have hw : PrimeCycle.value n (short n b) ∈ W := Submodule.subset_span ⟨b, rfl⟩
      simpa [Algebra.smul_def] using Submodule.smul_mem W (coeff n t b : ℚ) hw)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [← totient_order n hprime hco]
  have hdim := Submodule.finrank_mono hspan
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at hdim

/-- Integer coefficients have zero complex value exactly when their
tensor basis vector is zero. This is the relation-lattice comparison. -/
theorem total_eq_zero_iff (hprime : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) (c : Digits n → ℤ) :
    PrimeCycle.total n c = 0 ↔ canonical n c = 0 := by
  have hn (p : P) : 0 < n p := by
    have := (hprime p).two_le
    omega
  rw [PrimeCycle.total_expand n hn c]
  constructor
  · intro h
    have hh := Fintype.linearIndependent_iff.mp (short_independent n hprime hco)
      (fun b => (canonical n c b : ℚ)) (by simpa [Algebra.smul_def] using h)
    funext b
    exact_mod_cast hh b
  · intro h
    simp [h]

end
end Unity.CyclotomicRank
