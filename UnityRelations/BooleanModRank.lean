module

public import UnityRelations.AxisDiagonal

@[expose] public section

/-! At the characteristic prime, selecting either of its two Boolean
directions contributes the all-ones operator with opposite sign. All
other axes can be diagonalized, leaving independent rank-one slices.
This section proves the exact modular rank before counting the digits
within each Boolean block. -/

namespace Unity.BooleanModRank

open Finset Matrix AxisDiagonal MatrixDiscriminant
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] {P : Type*} [Fintype P] [DecidableEq P]
  (n : P → ℕ)

abbrev Digits := ∀ p, Fin (n p + 1)

def active (b : Digits n) : Finset P := univ.filter (fun p => b p ≠ 0)

omit [DecidableEq P] in
theorem tensor_diagonal (w : ∀ p, Fin (n p + 1) → K) :
    tensor (fun p => diagonal (w p)) = diagonal (fun b => ∏ p, w p (b p)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [tensor]
  · obtain ⟨p,hp⟩ := Function.ne_iff.mp hij
    rw [diagonal_apply_ne _ hij]
    exact prod_eq_zero (mem_univ p) (diagonal_apply_ne _ hp)

theorem projector_diag (S : Finset P) :
    tensor (fun p => (scaledProjector (n p) (decide (p ∈ S)) : Matrix _ _ K)) *
        tensor (fun p => basis (n p)) =
      tensor (fun p => basis (n p)) *
        diagonal (fun b : Digits n => if active n b = S then ∏ p, ((n p + 1 : ℕ) : K) else 0) := by
  let M (p : P) := (scaledProjector (n p) (decide (p ∈ S)) : Matrix _ _ K)
  let B (p : P) := (basis (n p) : Matrix _ _ K)
  let D (p : P) := diagonal (axisDiagonalEntry (K := K) (n p) (decide (p ∈ S)))
  change tensor M * tensor B = _
  rw [tensor_mul M B]
  have he : (fun p => M p * B p) = (fun p => B p * D p) :=
    funext fun p => projector_mul_basis (n p) _
  rw [he, ← tensor_mul B D]
  apply congrArg (tensor B * ·)
  change tensor (fun p => diagonal (axisDiagonalEntry (n p) (decide (p ∈ S)))) = _
  rw [tensor_diagonal]
  apply congrArg diagonal
  funext b
  by_cases h : active n b = S
  · rw [ite_eq_left h]
    apply prod_congr rfl
    intro p _
    have he : p ∈ S ↔ b p ≠ 0 := by simp [← h,active]
    simp [axisDiagonalEntry,he]
  · rw [ite_eq_right h]
    have hold : ∃ p, decide (p ∈ S) ≠ decide (b p ≠ 0) := by
      by_contra hh
      push Not at hh
      apply h
      ext p
      rw [show p ∈ active n b ↔ b p ≠ 0 by simp [active]]
      have H := hh p
      by_cases hp : p ∈ S <;> by_cases hb : b p = 0 <;> simp [hp,hb] at H ⊢
    obtain ⟨p,hn⟩ := hold
    exact prod_eq_zero (mem_univ p) (ite_eq_right hn)

section Repeats

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

def allSlices (M : Matrix B B K) : Matrix (I × B) (I × B) K :=
  fun i j => M i.2 j.2

def separate (M : Matrix B B K) : Matrix (I × B) (I × B) K :=
  fun i j => if i.1 = j.1 then M i.2 j.2 else 0

omit [Fintype I] [Fintype B] in
theorem separate_one : (separate (1 : Matrix B B K) : Matrix (I × B) _ _) = 1 := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [separate,Matrix.one_apply,Prod.ext_iff,h]

omit [DecidableEq B] in
theorem separate_mul (M N : Matrix B B K) :
    (separate M * separate N : Matrix (I × B) _ _) = separate (M * N) := by
  ext i j
  simp only [Matrix.mul_apply,separate,Fintype.sum_prod_type]
  by_cases hij : i.1 = j.1
  · simp_rw [← hij]
    simp [ite_mul,mul_ite]
  · rw [ite_eq_right hij]
    apply sum_eq_zero
    intro u _
    by_cases hu : i.1 = u
    · simp [← hu,hij]
    · simp [hu]

omit [DecidableEq B] in
theorem allSlices_mul_separate (M N : Matrix B B K) :
    (allSlices M * separate N : Matrix (I × B) _ _) = allSlices (M * N) := by
  ext i j
  simp only [Matrix.mul_apply,allSlices,separate,Fintype.sum_prod_type,mul_ite,mul_zero]
  rw [sum_comm]
  simp

omit [DecidableEq B] in
theorem separate_mul_allSlices (M N : Matrix B B K) :
    (separate M * allSlices N : Matrix (I × B) _ _) = allSlices (M * N) := by
  ext i j
  simp only [Matrix.mul_apply,allSlices,separate,Fintype.sum_prod_type,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] in
theorem allSlices_sum {T : Type*} (S : Finset T) (M : T → Matrix B B K) :
    (allSlices (∑ t ∈ S, M t) : Matrix (I × B) _ _) = ∑ t ∈ S, allSlices (M t) := by
  ext i j
  simp [allSlices, Matrix.sum_apply]

omit [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] in
theorem allSlices_sub (M N : Matrix B B K) :
    (allSlices (M-N) : Matrix (I × B) _ _) = allSlices M - allSlices N := rfl

end Repeats

variable {I : Type*} [Fintype I] [DecidableEq I]

def localNumerator (F₀ F₁ : Finset (Finset P)) : Matrix (I × Digits n) (I × Digits n) K :=
  (∑ S ∈ F₀, allSlices (tensor (fun p => scaledProjector (n p) (decide (p ∈ S))))) -
    ∑ S ∈ F₁, allSlices (tensor (fun p => scaledProjector (n p) (decide (p ∈ S))))

private theorem local_weight (F₀ F₁ : Finset (Finset P)) :
    (localNumerator n F₀ F₁ : Matrix (I × Digits n) _ K) *
        separate (tensor (fun p => basis (n p))) =
      separate (tensor (fun p => basis (n p))) *
        rankOneSlices (fun b : Digits n =>
          (if active n b ∈ F₀ then ∏ p, ((n p + 1 : ℕ) : K) else 0) -
          (if active n b ∈ F₁ then ∏ p, ((n p + 1 : ℕ) : K) else 0)) := by
  let B : Matrix (Digits n) _ K := tensor (fun p => basis (n p))
  -- Note order: diagonalization of each factor is M B = B D.
  have h (F : Finset (Finset P)) :
      (∑ S ∈ F, allSlices (tensor (fun p => scaledProjector (n p) (decide (p ∈ S))))) *
          (separate B : Matrix (I × Digits n) _ K) =
       separate B * rankOneSlices (fun b => if active n b ∈ F then ∏ p, ((n p + 1 : ℕ) : K) else 0) := by
    rw [sum_mul]
    have hd (S : Finset P) :
        allSlices (tensor (fun p => scaledProjector (n p) (decide (p ∈ S)))) *
          (separate B : Matrix (I × Digits n) _ K) =
          separate B * allSlices (diagonal (fun b => if active n b = S then ∏ p, ((n p + 1 : ℕ) : K) else 0)) := by
      rw [allSlices_mul_separate, show B = tensor (fun p => basis (n p)) from rfl,
        projector_diag, ← separate_mul_allSlices]
    simp_rw [hd]
    rw [← mul_sum]
    apply congrArg (separate B * ·)
    ext i j
    simp only [Matrix.sum_apply, allSlices, rankOneSlices, Matrix.diagonal_apply]
    by_cases hij : i.2 = j.2
    · simp [hij,eq_comm]
    · simp [hij]
  unfold localNumerator
  rw [sub_mul,h F₀,h F₁, ← mul_sub]
  congr 1
  ext i j
  by_cases hij : i.2 = j.2 <;> simp [rankOneSlices,hij]

set_option maxHeartbeats 1200000 in
theorem rank_localNumerator (i₀ : I) (hunit : ∀ p, ((n p + 1 : ℕ) : K) ≠ 0)
    (F₀ F₁ : Finset (Finset P)) :
    (localNumerator n F₀ F₁ : Matrix (I × Digits n) _ K).rank =
      Fintype.card {b : Digits n // (active n b ∈ F₀) ≠ (active n b ∈ F₁)} := by
  let B := (separate (tensor (fun p => basis (n p))) : Matrix (I × Digits n) _ K)
  let C := (separate (tensor (fun p => invBasis (n p))) : Matrix (I × Digits n) _ K)
  have hCB : C * B = 1 := by
    let BB (p : P) := (basis (n p) : Matrix _ _ K)
    let CC (p : P) := (invBasis (n p) : Matrix _ _ K)
    change separate (tensor CC) * separate (tensor BB) = 1
    rw [separate_mul,tensor_mul CC BB]
    have he : (fun p => CC p * BB p) = (fun p => 1) :=
      funext fun p => inverse_mul_basis (n p) (hunit p)
    rw [he,tensor_one,separate_one]
  have hBC : B * C = 1 := mul_eq_one_comm.mp hCB
  let w (b : Digits n) : K :=
    (if active n b ∈ F₀ then ∏ p, ((n p + 1 : ℕ) : K) else 0) -
    (if active n b ∈ F₁ then ∏ p, ((n p + 1 : ℕ) : K) else 0)
  let D : Matrix (I × Digits n) _ K := rankOneSlices w
  let A : Matrix (I × Digits n) _ K := localNumerator n F₀ F₁
  have hw : A * B = B * D := local_weight n F₀ F₁
  have hA : A = B * D * C := by rw [← hw, mul_assoc, hBC, mul_one]
  have hD : D = C * A * B := by rw [mul_assoc, hw, ← mul_assoc, hCB, one_mul]
  have he : A.rank = D.rank := by
    apply le_antisymm
    · rw [hA]
      exact (rank_mul_le_left (B * D) C).trans (rank_mul_le_right B D)
    · rw [hD]
      exact (rank_mul_le_left (C*A) B).trans (rank_mul_le_right C A)
  rw [he,show D = _ from rfl,rank_rankOneSlices i₀]
  have hw' (b : Digits n) : w b ≠ 0 ↔ (active n b ∈ F₀) ≠ (active n b ∈ F₁) := by
    let q := ∏ p, ((n p + 1 : ℕ) : K)
    have hq : q ≠ 0 := prod_ne_zero_iff.mpr fun p _ => hunit p
    change ((if active n b ∈ F₀ then q else 0) - (if active n b ∈ F₁ then q else 0)) ≠ 0 ↔ _
    by_cases h₀ : active n b ∈ F₀ <;> by_cases h₁ : active n b ∈ F₁ <;> simp [h₀,h₁,hq]
  exact Fintype.card_congr (Equiv.subtypeEquivRight hw')

end
end Unity.BooleanModRank
