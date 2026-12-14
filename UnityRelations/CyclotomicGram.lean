module

public import UnityRelations.CyclotomicConjugates
public import UnityRelations.BooleanProjector

@[expose] public section

/-! The genuine conjugate representation has Gram entries equal to the
product of 1 on an unchanged digit and −1/(p−1) on a changed digit.
This normalization is useful both for norm bounds and row contractions. -/
namespace Unity.CyclotomicGram

open Finset CyclotomicBox CyclotomicConjugates
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

def entry (p : P) (x y : Fin (n p+1)) : ℝ :=
  if x = y then 1 else -((n p : ℕ) : ℝ)⁻¹

def gram (x y : Digits n) : ℝ := ∏ p, entry n p (x p) (y p)

omit [DecidableEq P] in
theorem gram_self (x : Digits n) : gram n x x = 1 := by simp [gram,entry]

omit [Fintype P] [DecidableEq P] in
theorem phase_norm (p : P) : ‖PrimeCycle.phase n p‖ = 1 := by
  have h := congrArg norm (PrimeCycle.phase_primitive n p).pow_eq_one
  rw [norm_pow,norm_one] at h
  rcases lt_trichotomy ‖PrimeCycle.phase n p‖ 1 with hl | he | hg
  · have hh := pow_lt_pow_left₀ hl (norm_nonneg _) (by omega : n p + 1 ≠ 0)
    simp [h] at hh
  · exact he
  · have hh := pow_lt_pow_left₀ hg (by positivity : (0 : ℝ) ≤ 1) (by omega : n p + 1 ≠ 0)
    simp [h] at hh

omit [DecidableEq P] in
theorem valueAt_norm (b : BasisDigits n) (t : Digits n) : ‖valueAt n b t‖ = 1 := by
  simp [valueAt,norm_prod,norm_pow,phase_norm]

omit [Fintype P] [DecidableEq P] in
private theorem axis_add (p : P) (hp : 0 < n p) (x y : Fin (n p+1)) :
    (∑ b : Fin (n p), PrimeCycle.phase n p ^ (b.succ.val*x.val) *
       conj (PrimeCycle.phase n p ^ (b.succ.val*y.val))) =
      (n p : ℂ) * (entry n p x y : ℂ) := by
  let z := PrimeCycle.phase n p
  let w := z ^ x.val * conj (z ^ y.val)
  have hf : ∀ b : Fin (n p), z ^ (b.succ.val*x.val) *
       conj (z ^ (b.succ.val*y.val)) = w ^ b.succ.val := by
    intro b
    rw [mul_comm b.succ.val x.val, mul_comm b.succ.val y.val, pow_mul,pow_mul,map_pow,mul_pow]
  change (∑ b : Fin (n p), z ^ (b.succ.val*x.val) * conj (z ^ (b.succ.val*y.val))) = _
  simp only [hf]
  have hstar (t : Fin (n p+1)) : z ^ t.val * conj (z ^ t.val) = 1 := by
    rw [Complex.mul_conj]
    have h : ‖z ^ t.val‖ = 1 := by simp [z,norm_pow,phase_norm]
    simp [← Complex.sq_norm,h]
  by_cases h : x = y
  · subst y
    simp [entry,w,hstar]
  · have hw : w ≠ 1 := by
      intro he
      apply h
      have he' : z ^ x.val = z ^ y.val := by
        have H := congrArg (fun s : ℂ => s * z ^ y.val) he
        have HH : conj (z ^ y.val) * z ^ y.val = 1 := by rw [mul_comm,hstar]
        simpa only [w,mul_assoc,HH,mul_one,one_mul] using H
      exact Fin.ext ((PrimeCycle.phase_primitive n p).pow_inj x.isLt y.isLt he')
    have hw' : w ^ (n p+1) = 1 := by
      dsimp only [w]
      rw [mul_pow,← map_pow]
      have H (t : Fin (n p+1)) : (z ^ t.val) ^ (n p+1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, (PrimeCycle.phase_primitive n p).pow_eq_one, one_pow]
      simp [H]
    have H := geom_sum_mul w (n p+1)
    rw [hw',sub_self] at H
    have hs : ∑ i ∈ range (n p+1), w ^ i = 0 :=
      (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hw)
    rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero,pow_zero] at hs
    have hs' : (∑ i : Fin (n p), w ^ i.succ.val) = -1 := by linear_combination hs
    rw [hs',entry,ite_eq_right h]
    push_cast
    have hnp : (n p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [mul_neg, mul_inv_cancel₀ hnp]

theorem conjugate_sum (hn : ∀ p, 0 < n p) (x y : Digits n) :
    (∑ b : BasisDigits n, valueAt n b x * conj (valueAt n b y)) =
      (Fintype.card (BasisDigits n) : ℂ) * (gram n x y : ℂ) := by
  unfold valueAt gram
  simp_rw [map_prod,← prod_mul_distrib]
  let f (p : P) (b : Fin (n p)) : ℂ := PrimeCycle.phase n p ^ (b.succ.val*(x p).val) *
    conj (PrimeCycle.phase n p ^ (b.succ.val*(y p).val))
  change (∑ b : (∀ p, Fin (n p)), ∏ p, f p (b p)) = _
  rw [← Fintype.prod_sum f]
  dsimp only [f]
  simp_rw [axis_add n _ (hn _)]
  rw [Fintype.card_pi,Nat.cast_prod,Complex.ofReal_prod,← prod_mul_distrib]
  simp

theorem norm_energy (hn : ∀ p, 0 < n p) (c : Digits n → ℤ) :
    (∑ b : BasisDigits n, ‖totalAt n b c‖ ^ 2) =
      (Fintype.card (BasisDigits n) : ℝ) * ∑ x, ∑ y, (c x : ℝ)*(c y : ℝ)*gram n x y := by
  have H : (∑ b : BasisDigits n, ((‖totalAt n b c‖ ^ 2 : ℝ) : ℂ)) =
      (Fintype.card (BasisDigits n) : ℂ) * ∑ x, ∑ y, (c x : ℂ)*(c y : ℂ)*(gram n x y : ℂ) := by
    simp_rw [Complex.sq_norm,← Complex.mul_conj,totalAt,map_sum,sum_mul,mul_sum,map_mul,map_intCast]
    change (∑ b : BasisDigits n, ∑ x : Digits n, ∑ y : Digits n,
      ((c x : ℂ) * valueAt n b x) * ((c y : ℂ) * conj (valueAt n b y))) = _
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (BasisDigits n)))]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    have h (b : BasisDigits n) : ((c x : ℂ) * valueAt n b x) *
      ((c y : ℂ) * conj (valueAt n b y)) = ((c x : ℂ) * (c y : ℂ)) *
      (valueAt n b x * conj (valueAt n b y)) := by ring
    rw [sum_congr rfl (fun b _ => h b),← mul_sum,conjugate_sum n hn]
    ring
  exact_mod_cast H

/-- The sum of squared Gram entries in any column factors exactly. -/
theorem sum_sq (hn : ∀ p, 0 < n p) (y : Digits n) :
    ∑ x, gram n x y ^ 2 = ∏ p, (1 + ((n p : ℕ) : ℝ)⁻¹) := by
  simp only [gram,← prod_pow]
  let f (p : P) (x : Fin (n p+1)) := entry n p x (y p) ^ 2
  change (∑ x : (∀ p, Fin (n p+1)), ∏ p, f p (x p)) = _
  rw [← Fintype.prod_sum f]
  dsimp only [f]
  apply prod_congr rfl
  intro p _
  have hpos : (n p : ℝ) ≠ 0 := by exact_mod_cast (hn p).ne'
  rw [← add_sum_erase univ (fun x => entry n p x (y p) ^ 2) (mem_univ _)]
  have he : (∑ x ∈ univ.erase (y p), entry n p x (y p) ^ 2) =
      ∑ x ∈ univ.erase (y p), ((n p : ℝ)⁻¹)^2 := by
    apply sum_congr rfl
    intro x hx
    simp [entry,(mem_erase.mp hx).1]
  rw [he,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [entry,nsmul_eq_mul]
  field_simp

end
end Unity.CyclotomicGram
