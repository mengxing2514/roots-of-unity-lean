module

public import UnityRelations.BoundaryMatrix

@[expose] public section

/-! The full sum-zero block has scalar commutant under independent digit
permutations. This weaker characterization avoids needing a simultaneous
factorization of the high and low integer lattices. -/
namespace Unity.CyclotomicCommutant

open Finset Matrix BooleanProjector BooleanModRank AxisDiagonal MatrixDiscriminant
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

def denom : K := ∏ p, ((n p+1:ℕ):K)

def sumZero : Matrix (Digits n) (Digits n) K := tensor (fun p => scaledProjector (n p) true)

theorem invariant_diagonal (hn : ∀ p, 0 < n p)
    (Q : Matrix (Digits n) (Digits n) K) (hq : Invariant n Q) :
    ∃ e : Finset P → K, Q * eigenBasis n =
      eigenBasis n * diagonal (fun b => e (active n b)) := by
  let qs (S : Finset P) := Q (fun _ => 0)
    (fun p => if p ∈ S then 0 else ⟨1,by have := hn p; omega⟩)
  have hpattern : Q = ∑ S ∈ (univ : Finset P).powerset, qs S • pattern n S := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pattern_apply,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq]
    simp only [mem_powerset,subset_univ,ite_true]
    symm
    apply entries_eq n Q hq
    ext p
    by_cases hp : x p = y p
    · simp [equalityMask,hp]
    · simp [equalityMask,Fin.ext_iff]
  let e (T : Finset P) : K := ∑ S ∈ (univ : Finset P).powerset, qs S * ∏ p, patternValue n p S T
  refine ⟨e,?_⟩
  rw [hpattern,sum_mul]
  simp only [smul_mul_assoc,pattern_diagonal,← mul_smul_comm,← mul_sum]
  apply congrArg (eigenBasis n * ·)
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply,e]
  by_cases heq : x = y <;> simp [heq]

theorem scalar_on_top (hn : ∀ p, 0 < n p) (hu : ∀ p, ((n p+1:ℕ):K) ≠ 0)
    (Q : Matrix (Digits n) (Digits n) K) (hq : Invariant n Q)
    (hQA : Q * sumZero n = (denom (K := K) n) • Q) :
    ∃ c : K, Q = c • sumZero n := by
  obtain ⟨e,he⟩ := invariant_diagonal n hn Q hq
  let B : Matrix (Digits n) (Digits n) K := eigenBasis n
  let C : Matrix (Digits n) (Digits n) K := eigenInverse n
  let D := diagonal (fun b : Digits n => e (active n b))
  let E := diagonal (fun b : Digits n => if active n b = univ then (denom n : K) else 0)
  let N : K := denom n
  let A : Matrix (Digits n) (Digits n) K := sumZero n
  have hCB : C*B=1 := inv_eigen n hu
  have hBC : B*C=1 := mul_eq_one_comm.mp hCB
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr fun p _ => hu p
  have hAB : A*B=B*E := by
    simpa only [A,sumZero,B,eigenBasis,E,denom,mem_univ,decide_true] using
      (BooleanModRank.projector_diag (K := K) n (univ : Finset P))
  have hQB : Q*B=B*D := he
  have h' : B*(D*E)=B*(N • D) := calc
    _ = (B*D)*E := (mul_assoc ..).symm
    _ = Q*(B*E) := by rw [← hQB,mul_assoc]
    _ = (Q*A)*B := by rw [← hAB,mul_assoc]
    _ = _ := by change (Q*sumZero n)*B = _; rw [hQA,smul_mul_assoc,hQB,mul_smul_comm]
  have hDE : D*E=N • D := by
    have H := congrArg (C * ·) h'
    simpa only [← mul_assoc,hCB,one_mul] using H
  have hD (b : Digits n) (hb : active n b ≠ univ) : e (active n b) = 0 := by
    have H := congrFun (congrFun hDE b) b
    simp only [D,E,diagonal_mul_diagonal,diagonal_apply_eq,hb,ite_false,mul_zero,
      Matrix.smul_apply,smul_eq_mul] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hN
  let c := e univ / N
  have hDE' : D = c • E := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases hb : active n i = univ
      · simp [D,E,N,c,hb,div_mul_cancel₀ _ hN]
      · simp [D,E,hb,hD i hb]
    · simp [D,E,h]
  refine ⟨c,?_⟩
  have H : Q*B=(c • A)*B := by rw [hQB,hDE',smul_mul_assoc,hAB,mul_smul_comm]
  have H' := congrArg (· * C) H
  simpa only [mul_assoc,hBC,mul_one] using H'

theorem scalar_on_top_left (hn : ∀ p, 0 < n p) (hu : ∀ p, ((n p+1:ℕ):K) ≠ 0)
    (Q : Matrix (Digits n) (Digits n) K) (hq : Invariant n Q)
    (hAQ : sumZero n * Q = (denom (K := K) n) • Q) :
    ∃ c : K, Q = c • sumZero n := by
  obtain ⟨e,he⟩ := invariant_diagonal n hn Q hq
  let B : Matrix (Digits n) (Digits n) K := eigenBasis n
  let C : Matrix (Digits n) (Digits n) K := eigenInverse n
  let D := diagonal (fun b : Digits n => e (active n b))
  let E := diagonal (fun b : Digits n => if active n b = univ then (denom n : K) else 0)
  let N : K := denom n
  let A : Matrix (Digits n) (Digits n) K := sumZero n
  have hCB : C*B=1 := inv_eigen n hu
  have hBC : B*C=1 := mul_eq_one_comm.mp hCB
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr fun p _ => hu p
  have hAB : A*B=B*E := by
    simpa only [A,sumZero,B,eigenBasis,E,denom,mem_univ,decide_true] using
      (BooleanModRank.projector_diag (K := K) n (univ : Finset P))
  have hQB : Q*B=B*D := he
  have h' : B*(E*D)=B*(N • D) := calc
    _ = (B*E)*D := (mul_assoc ..).symm
    _ = A*(B*D) := by rw [← hAB,mul_assoc]
    _ = (A*Q)*B := by rw [← hQB,mul_assoc]
    _ = _ := by change (sumZero n*Q)*B = _; rw [hAQ,smul_mul_assoc,hQB,mul_smul_comm]
  have hDE : E*D=N • D := by
    have H := congrArg (C * ·) h'
    simpa only [← mul_assoc,hCB,one_mul] using H
  have hD (b : Digits n) (hb : active n b ≠ univ) : e (active n b) = 0 := by
    have H := congrFun (congrFun hDE b) b
    simp only [D,E,diagonal_mul_diagonal,diagonal_apply_eq,hb,ite_false,zero_mul,
      Matrix.smul_apply,smul_eq_mul] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hN
  let c := e univ / N
  have hDE' : D = c • E := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases hb : active n i = univ
      · simp [D,E,N,c,hb,div_mul_cancel₀ _ hN]
      · simp [D,E,hb,hD i hb]
    · simp [D,E,h]
  refine ⟨c,?_⟩
  have H : Q*B=(c • A)*B := by rw [hQB,hDE',smul_mul_assoc,hAB,mul_smul_comm]
  have H' := congrArg (· * C) H
  simpa only [mul_assoc,hBC,mul_one] using H'

end
end Unity.CyclotomicCommutant
