module

public import UnityRelations.CyclotomicBox
public import UnityRelations.Colouring13
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-! Bridge from the explicit tensor coordinates to the actual complex roots
of unity. The only axis relation required is the sum of a whole prime cycle. -/

namespace Unity.PrimeCycle

open Finset CyclotomicBox
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

def phase (p : P) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n p + 1))

omit [Fintype P] [DecidableEq P] in
theorem phase_primitive (p : P) : IsPrimitiveRoot (phase n p) (n p + 1) := by
  simpa [phase, Nat.cast_add, Nat.cast_one] using
    Complex.isPrimitiveRoot_exp (n p + 1) (by omega)

def value (t : Digits n) : ℂ := ∏ p, phase n p ^ (t p).val

def root (t : Digits n) : Colouring13.Root :=
  ⟨value n t, by
    let M := ∏ p, (n p + 1)
    refine ⟨M, prod_pos fun p _ => by omega, ?_⟩
    rw [value, ← prod_pow]
    apply prod_eq_one
    intro p hp
    rw [← pow_mul]
    exact (phase_primitive n p).pow_eq_one_iff_dvd _ |>.mpr
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => n q + 1) hp) _)⟩

theorem raise_value (p : P) (t : Digits n) :
    (value n t) ^ (∏ q ∈ univ.erase p, (n q + 1)) =
      (phase n p) ^ ((t p).val * ∏ q ∈ univ.erase p, (n q + 1)) := by
  let C := ∏ q ∈ univ.erase p, (n q + 1)
  have h (q : P) (hq : q ∈ univ.erase p) : ((phase n q) ^ (t q).val) ^ C = 1 := by
    rw [← pow_mul]
    exact (phase_primitive n q).pow_eq_one_iff_dvd _ |>.mpr
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => n j + 1) hq) _)
  change (value n t) ^ C = (phase n p) ^ ((t p).val * C)
  rw [value, ← prod_pow, ← mul_prod_erase univ (fun q => (phase n q ^ (t q).val)^C)
    (mem_univ p), prod_eq_one h, mul_one, pow_mul]

theorem value_injective (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) :
    Function.Injective (value n) := by
  intro a b heq
  funext p
  let C := ∏ q ∈ univ.erase p, (n q + 1)
  have hC : (n p + 1).Coprime C := Nat.coprime_prod_right_iff.mpr
    fun q hq => hco p q (mem_erase.mp hq).1.symm
  have hp := phase_primitive n p
  have hpw : phase n p ^ ((a p).val * C) = phase n p ^ ((b p).val * C) := by
    rw [← raise_value n p a, ← raise_value n p b, heq]
  have hmod := ((hp.isOfFinOrder (by omega)).pow_eq_pow_iff_modEq).mp hpw
  rw [← hp.eq_orderOf] at hmod
  have h := Nat.ModEq.cancel_right_of_coprime hC hmod
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (a p).isLt, Nat.mod_eq_of_lt (b p).isLt] using h

def embed (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) :
    Digits n ↪ Colouring13.Root :=
  ⟨root n, fun _ _ h => value_injective n hco (congrArg Subtype.val h)⟩

omit [Fintype P] [DecidableEq P] in
private theorem phase_expand (p : P) (hn : 0 < n p) (t : Fin (n p + 1)) :
    phase n p ^ t.val =
      ∑ b : Fin (n p), (digitCoeff t b : ℂ) * phase n p ^ (b.succ).val := by
  classical
  refine Fin.cases ?_ (fun b => ?_) t
  · have hh := (phase_primitive n p).geom_sum_eq_zero (show 1 < n p + 1 by omega)
    rw [← Fin.sum_univ_eq_sum_range (fun r => phase n p ^ r), Fin.sum_univ_succ] at hh
    simp only [digitCoeff, ite_true, Int.cast_neg, Int.cast_one, neg_one_mul,
      sum_neg_distrib]
    exact (eq_neg_of_add_eq_zero_left hh)
  · simp [digitCoeff, Fin.succ_ne_zero, Fin.succ_inj, apply_ite]

theorem value_expand (hn : ∀ p, 0 < n p) (t : Digits n) :
    value n t = ∑ b, (coeff n t b : ℂ) * value n (short n b) := by
  classical
  simp only [value, coeff, short, Int.cast_prod]
  calc
    _ = ∏ p, ∑ b, (digitCoeff (t p) b : ℂ) * phase n p ^ (b.succ).val :=
      prod_congr rfl fun p _ => phase_expand n p (hn p) (t p)
    _ = _ := by
      rw [Fintype.prod_sum (fun p b => (digitCoeff (t p) b : ℂ) * phase n p ^ (b.succ).val)]
      exact sum_congr rfl fun _ _ => prod_mul_distrib

def total (c : Digits n → ℤ) : ℂ := ∑ t, (c t : ℂ) * value n t

theorem total_expand (hn : ∀ p, 0 < n p) (c : Digits n → ℤ) :
    total n c = ∑ b, (canonical n c b : ℂ) * value n (short n b) := by
  classical
  unfold total
  have h : (∑ t, (c t : ℂ) * value n t) =
      ∑ t, (c t : ℂ) * ∑ b, (coeff n t b : ℂ) * value n (short n b) :=
    sum_congr rfl fun t _ => congrArg ((c t : ℂ) * ·) (value_expand n hn t)
  rw [h]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [canonical, Int.cast_sum, Int.cast_mul, sum_mul]

end
end Unity.PrimeCycle
