module

public import UnityRelations.CyclotomicNorm

@[expose] public section

/-! All the actual Galois phases of a squarefree circle are obtained
by taking a nonzero exponent on each prime factor. This matches the
coordinate norm bound used in the rough-support argument. -/

namespace Unity.CyclotomicConjugates

open Finset CyclotomicBox CyclotomicRank Polynomial
open scoped Classical BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

omit [Fintype P] in
private theorem order_dvd_of_dvd_each
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))
    {e : ℕ} (he : ∀ p, n p + 1 ∣ e) (S : Finset P) :
    (∏ p ∈ S, (n p + 1)) ∣ e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have hC : (n p + 1).Coprime (∏ q ∈ S, (n q + 1)) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => hco p q (fun h => hp (h ▸ hq)))
    exact hC.mul_dvd_of_dvd_of_dvd (he p) ih

theorem primitive_of_digits
    (hp : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) (u : Digits n)
    (hu : ∀ p, u p ≠ 0) :
    IsPrimitiveRoot (PrimeCycle.value n u) (order n) := by
  refine ⟨value_order n u, ?_⟩
  intro e he
  apply order_dvd_of_dvd_each n hco _ univ
  intro p
  let C := ∏ q ∈ univ.erase p, (n q + 1)
  have hC : (n p + 1).Coprime C := Nat.coprime_prod_right_iff.mpr
    fun q hq => hco p q (mem_erase.mp hq).1.symm
  have hpw : PrimeCycle.phase n p ^ (((u p).val * C) * e) = 1 := by
    rw [pow_mul, ← PrimeCycle.raise_value n p u, ← pow_mul, mul_comm C e, pow_mul, he, one_pow]
  have hd := ((PrimeCycle.phase_primitive n p).pow_eq_one_iff_dvd _).mp hpw
  have hd' := (hp p).dvd_mul.mp hd
  have h0 : (u p).val ≠ 0 := fun h => hu p (Fin.ext h)
  have hnd : ¬ n p + 1 ∣ (u p).val := fun h => (not_le_of_gt (u p).isLt)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
  exact hd'.resolve_left (fun h => ((hp p).dvd_mul.mp h).elim hnd
    (fun hc => (hp p).not_dvd_one (by simpa [Nat.Coprime, hC] using Nat.dvd_gcd (dvd_refl (n p + 1)) hc)))

/-- The shortened tensor indices enumerate all primitive roots of the
product order, without multiplicities. -/
def primitiveEquiv
    (hp : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) :
    BasisDigits n ≃ ↥(primitiveRoots (order n) ℂ) := by
  let f := fun b : BasisDigits n => (⟨PrimeCycle.value n (short n b),
    (mem_primitiveRoots (order_pos n)).mpr (primitive_of_digits n hp hco (short n b)
      (fun p => Fin.succ_ne_zero _))⟩ : ↥(primitiveRoots (order n) ℂ))
  have hi : Function.Injective f := by
    intro a b he
    have h := PrimeCycle.value_injective n hco (congrArg Subtype.val he)
    funext p
    exact Fin.succ_injective _ (congrFun h p)
  have hc : Fintype.card (BasisDigits n) = Fintype.card ↥(primitiveRoots (order n) ℂ) := by
    rw [Fintype.card_coe,Complex.card_primitiveRoots,totient_order n hp hco]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩)

def valueAt (b : BasisDigits n) (t : Digits n) : ℂ :=
  ∏ p, PrimeCycle.phase n p ^ ((b p).succ.val * (t p).val)

def totalAt (b : BasisDigits n) (c : Digits n → ℤ) : ℂ :=
  ∑ t, (c t : ℂ) * valueAt n b t

def residue (e : ℕ) : Digits n := fun p => ⟨e % (n p + 1), Nat.mod_lt _ (by omega)⟩

omit [DecidableEq P] in
theorem valueAt_residue (b : BasisDigits n) (e : ℕ) :
    valueAt n b (residue n e) = (PrimeCycle.value n (short n b)) ^ e := by
  unfold valueAt PrimeCycle.value
  rw [← prod_pow]
  apply prod_congr rfl
  intro p _
  simp only [residue,short,pow_mul]
  have hper : (PrimeCycle.phase n p ^ (b p).succ.val) ^ (n p + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, (PrimeCycle.phase_primitive n p).pow_eq_one, one_pow]
  have he := (Nat.mod_add_div e (n p + 1)).symm
  conv_rhs => rw [he, pow_add, pow_mul, hper, one_pow, mul_one]

/-- The arrays of conjugates of a nonzero projected integer relation
have normalized squared Euclidean norm at least one. -/
theorem mean_sq_ge_one (hp : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))
    (c : Digits n → ℤ) (hc : PrimeCycle.total n c ≠ 0) :
    1 ≤ (Fintype.card (BasisDigits n) : ℝ)⁻¹ * ∑ b, ‖totalAt n b c‖ ^ 2 := by
  have hn (p : P) : 0 < n p := by have := (hp p).two_le; omega
  let b₀ : BasisDigits n := fun p => ⟨0,hn p⟩
  let z := PrimeCycle.value n (short n b₀)
  have hval (t : Digits n) : valueAt n b₀ t = PrimeCycle.value n t := by
    unfold valueAt PrimeCycle.value
    exact prod_congr rfl fun p _ => by simp [b₀]
  have hz := primitive_of_digits n hp hco (short n b₀) (fun p => Fin.succ_ne_zero _)
  have hN : order n ≠ 0 := (order_pos n).ne'
  have : NeZero (order n) := ⟨hN⟩
  have hes (t : Digits n) : ∃ e : ℕ, z ^ e = PrimeCycle.value n t := by
    obtain ⟨e,_,he⟩ := hz.eq_pow_of_pow_eq_one (value_order n t)
    exact ⟨e,he⟩
  choose e he using hes
  have heq (t : Digits n) : residue n (e t) = t := by
    apply PrimeCycle.value_injective n hco
    rw [← hval, valueAt_residue]
    exact he t
  let f : ℤ[X] := ∑ t, C (c t) * X ^ (e t)
  have hf (b : BasisDigits n) :
      CyclotomicNorm.read f (PrimeCycle.value n (short n b)) = totalAt n b c := by
    change (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (PrimeCycle.value n (short n b))) f = _
    unfold f totalAt
    rw [map_sum]
    apply sum_congr rfl
    intro t _
    change eval₂ (Int.castRingHom ℂ) (PrimeCycle.value n (short n b))
      (C (c t) * X ^ e t) = _
    rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    rw [← valueAt_residue,heq]
    rfl
  have htotal : totalAt n b₀ c = PrimeCycle.total n c := by simp [totalAt,PrimeCycle.total,hval]
  have hr : CyclotomicNorm.read f z ≠ 0 := by
    change CyclotomicNorm.read f (PrimeCycle.value n (short n b₀)) ≠ 0
    rwa [hf b₀,htotal]
  have hmain := CyclotomicNorm.one_le_mean_sq (order_pos n) hz hr
  let d := primitiveEquiv n hp hco
  have hsum :
      ∑ b : BasisDigits n, ‖totalAt n b c‖ ^ 2 =
        ∑ w ∈ primitiveRoots (order n) ℂ, ‖CyclotomicNorm.read f w‖ ^ 2 := by
    simp_rw [← hf]
    refine (d.sum_comp (fun w => ‖CyclotomicNorm.read f (w : ℂ)‖ ^ 2)).trans ?_
    exact (Finset.sum_subtype (p := fun w : ℂ => w ∈ primitiveRoots (order n) ℂ)
      (primitiveRoots (order n) ℂ) (fun _ => Iff.rfl)
      (fun w => ‖CyclotomicNorm.read f w‖ ^ 2)).symm
  rw [hsum,Fintype.card_congr d,Fintype.card_coe]
  exact hmain

end
end Unity.CyclotomicConjugates
