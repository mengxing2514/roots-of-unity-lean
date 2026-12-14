module

public import UnityRelations.BooleanModRank
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! An invariant orthogonal projector can be classified without an
irreducible representation argument. A matrix entry sees only the
coordinate equality pattern of its two indices. Diagonalizing this
matrix algebra reduces idempotence to a Boolean choice on each block. -/

namespace Unity.BooleanProjector

open Finset Matrix MatrixDiscriminant AxisDiagonal BooleanModRank
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

abbrev Grid := Digits n

def equalityMask (x y : Grid n) : Finset P := univ.filter (fun p => x p = y p)

def permute (σ : ∀ p : P, Equiv.Perm (Fin (n p + 1))) (x : Grid n) : Grid n :=
  fun p => σ p (x p)

def Invariant (Q : Matrix (Grid n) (Grid n) K) : Prop :=
  ∀ σ x y, Q (permute n σ x) (permute n σ y) = Q x y

private theorem simultaneous {α : Type*} [DecidableEq α] (a b c d : α) (h : a=b ↔ c=d) :
    ∃ σ : Equiv.Perm α, σ a = c ∧ σ b = d := by
  let σ := Equiv.swap a c
  have ha : σ a = c := Equiv.swap_apply_left _ _
  by_cases hab : a = b
  · exact ⟨σ,ha, by rw [← hab,ha,h.mp hab]⟩
  · have hc : c ≠ d := fun e => hab (h.mpr e)
    have hb : σ b ≠ c := fun e => hab (σ.injective (ha.trans e.symm))
    let τ := Equiv.swap (σ b) d
    refine ⟨σ.trans τ, ?_, ?_⟩
    · change τ (σ a) = c
      rw [ha]
      exact Equiv.swap_apply_of_ne_of_ne hb.symm hc
    · exact Equiv.swap_apply_left _ _

omit [Field K] [DecidableEq P] in
theorem entries_eq (Q : Matrix (Grid n) (Grid n) K) (hQ : Invariant n Q)
    {x y u v : Grid n} (h : equalityMask n x y = equalityMask n u v) :
    Q x y = Q u v := by
  have hex (p : P) : ∃ σ : Equiv.Perm (Fin (n p+1)), σ (x p) = u p ∧ σ (y p) = v p := by
    apply simultaneous
    simpa [equalityMask] using Iff.of_eq (congrArg (p ∈ ·) h)
  choose σ h₁ h₂ using hex
  exact (hQ σ x y).symm.trans (by rw [show permute n σ x = u from funext h₁,
    show permute n σ y = v from funext h₂])

def pattern (S : Finset P) : Matrix (Grid n) (Grid n) K :=
  tensor (fun p => if p ∈ S then 1 else allOnes (n p) - 1)

theorem pattern_apply (S : Finset P) (x y : Grid n) :
    (pattern n S : Matrix _ _ K) x y = if equalityMask n x y = S then 1 else 0 := by
  have hF (p : P) :
      ((if p ∈ S then 1 else allOnes (n p) - 1) : Matrix _ _ K) (x p) (y p) =
        if (x p = y p) ↔ p ∈ S then 1 else 0 := by
    by_cases h₁ : p ∈ S <;> by_cases h₂ : x p = y p <;> simp [Matrix.one_apply,allOnes,h₁,h₂]
  unfold pattern tensor
  simp_rw [hF]
  by_cases h : equalityMask n x y = S
  · rw [ite_eq_left h]
    apply prod_eq_one
    intro p _
    have he : (x p = y p) ↔ p ∈ S := by rw [← h]; simp [equalityMask]
    simp [he]
  · rw [ite_eq_right h]
    have h' : ∃ p, ¬ ((x p = y p) ↔ p ∈ S) := by
      by_contra hn
      push Not at hn
      apply h
      ext p
      exact (by simp [equalityMask,hn p])
    obtain ⟨p,hp⟩ := h'
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

def eigenBasis : Matrix (Grid n) (Grid n) K := tensor (fun p => basis (n p))

def eigenInverse : Matrix (Grid n) (Grid n) K := tensor (fun p => invBasis (n p))

theorem inv_eigen (hu : ∀ p, ((n p+1:ℕ):K) ≠ 0) :
    (eigenInverse n : Matrix _ _ K) * eigenBasis n = 1 := by
  unfold eigenInverse eigenBasis
  rw [tensor_mul]
  simp_rw [inverse_mul_basis _ (hu _)]
  exact tensor_one

def patternValue (i : P) (S T : Finset P) : K :=
  if i ∈ S then 1 else if i ∈ T then -1 else n i

theorem pattern_diagonal (S : Finset P) :
    (pattern n S : Matrix _ _ K) * eigenBasis n =
      eigenBasis n * diagonal (fun b => ∏ p, patternValue n p S (active n b)) := by
  let A (p : P) : Matrix (Fin (n p+1)) _ K := if p ∈ S then 1 else allOnes (n p) - 1
  let B (p : P) : Matrix (Fin (n p+1)) _ K := basis (n p)
  let D (p : P) := diagonal (fun j : Fin (n p+1) =>
    if p ∈ S then (1 : K) else if j ≠ 0 then -1 else n p)
  have he (p : P) : A p * B p = B p * D p := by
    by_cases hp : p ∈ S
    · simp [A,D,hp]
    · simp only [A,hp,ite_false,sub_mul,one_mul]
      unfold B
      rw [allOnes_mul_basis]
      ext i j
      simp only [D,Matrix.sub_apply,mul_diagonal]
      by_cases hj : j = 0
      · subst j
        simp [axisDiagonalEntry,basis,hp]
      · simp [axisDiagonalEntry,hj,hp]
  change tensor A * tensor B = tensor B * _
  rw [tensor_mul]
  simp_rw [he]
  rw [← tensor_mul B D]
  apply congrArg (tensor B * ·)
  unfold D
  rw [tensor_diagonal n]
  simp [patternValue,active]

def BlockSum (F : Finset (Finset P)) : Matrix (Grid n) (Grid n) K :=
  ∑ S ∈ F, tensor (fun p => scaledProjector (n p) (decide (p ∈ S)))

theorem from_invariance
    (hwide : ∀ p, 0 < n p) (hu : ∀ p, ((n p+1:ℕ):K) ≠ 0)
    (Q : Matrix (Grid n) (Grid n) K) (hQ : Invariant n Q) (hi : Q*Q=Q) :
    ∃ F ⊆ (univ : Finset P).powerset,
      (∏ p, ((n p+1:ℕ):K)) • Q = BlockSum n F := by
  classical
  let qs (S : Finset P) := Q (fun _ => 0)
    (fun p => if p ∈ S then 0 else ⟨1,by have := hwide p; omega⟩)
  have hpattern : Q = ∑ S ∈ (univ : Finset P).powerset, qs S • pattern n S := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pattern_apply,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq]
    simp only [mem_powerset,subset_univ,ite_true]
    symm
    apply entries_eq n Q hQ
    ext p
    by_cases hp : x p = y p
    · simp [equalityMask,hp]
    · simp [equalityMask,Fin.ext_iff]
  let eig (T : Finset P) : K := ∑ S ∈ (univ : Finset P).powerset, qs S * ∏ p, patternValue n p S T
  let B := (eigenBasis n : Matrix _ _ K)
  let C := (eigenInverse n : Matrix _ _ K)
  let D := diagonal (fun b : Grid n => eig (active n b))
  have hCB : C * B = 1 := inv_eigen n hu
  have hBC : B * C = 1 := mul_eq_one_comm.mp hCB
  have hdiag : Q * B = B * D := by
    change Q * eigenBasis n = eigenBasis n * D
    rw [hpattern,sum_mul]
    simp only [smul_mul_assoc,pattern_diagonal,← mul_smul_comm,← mul_sum]
    apply congrArg (eigenBasis n * ·)
    ext x y
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,D,diagonal_apply,eig]
    by_cases heq : x = y <;> simp [heq]
  have hd : D*D=D := by
    have HH : B * (D*D) = B * D := calc
      _ = (B * D) * D := (mul_assoc ..).symm
      _ = Q * (B * D) := by rw [← hdiag,mul_assoc,hdiag]
      _ = _ := by rw [← hdiag,← mul_assoc,hi]
    have H := congrArg (C * ·) HH
    simpa only [← mul_assoc,hCB,one_mul] using H
  have hv (b : Grid n) : eig (active n b) = 0 ∨ eig (active n b) = 1 := by
    have H := congrFun (congrFun hd b) b
    change (diagonal (fun b : Grid n => eig (active n b)) *
      diagonal (fun b : Grid n => eig (active n b))) b b = _ at H
    simp only [D,diagonal_mul_diagonal,diagonal_apply_eq] at H
    have he : eig (active n b) * (eig (active n b) - 1) = 0 := by
      rw [mul_sub,H,mul_one,sub_self]
    exact (mul_eq_zero.mp he).imp id sub_eq_zero.mp
  let F := (univ : Finset P).powerset.filter (fun S => eig S = 1)
  refine ⟨F,filter_subset _ _,?_⟩
  let W : K := ∏ p, ((n p+1:ℕ):K)
  have hd' : D = diagonal (fun b : Grid n => if active n b ∈ F then 1 else 0) := by
    apply congrArg diagonal
    funext b
    simp only [F,mem_filter,mem_powerset,subset_univ,true_and]
    rcases hv b with h | h <;> simp [h]
  have hblock : (BlockSum n F : Matrix _ _ K) * B =
      B * diagonal (fun b : Grid n => if active n b ∈ F then W else 0) := by
    unfold BlockSum
    rw [sum_mul]
    change (∑ S ∈ F, tensor (fun p => scaledProjector (n p) (decide (p ∈ S))) *
      tensor (fun p => basis (n p))) = _
    simp only [projector_diag,← mul_sum]
    apply congrArg (eigenBasis n * ·)
    ext i j
    simp only [Matrix.sum_apply,diagonal_apply]
    by_cases h : i = j <;> simp [h,eq_comm,W]
  have hm : (W • Q) * B = BlockSum n F * B := by
    rw [smul_mul_assoc,hdiag,hblock,hd',← mul_smul_comm]
    apply congrArg (B * ·)
    ext i j
    by_cases hj : i = j <;> by_cases hb : active n i ∈ F <;>
      simp [Matrix.smul_apply,hj]
  have H := congrArg (· * C) hm
  simpa only [mul_assoc,hBC,mul_one] using H

end
end Unity.BooleanProjector
