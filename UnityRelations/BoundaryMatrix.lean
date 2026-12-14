module

public import UnityRelations.BooleanProjector
public import UnityRelations.Boundary

@[expose] public section

/-! Exact local ranks of the integral Boolean-projector numerator, with the
active-set multiplicities retained. -/
namespace Unity.BoundaryMatrix

open Finset Matrix MatrixDiscriminant AxisDiagonal BooleanModRank
open scoped BigOperators Classical
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

abbrev Away (p : P) := {q : P // q ≠ p}
abbrev D (p : P) := Digits (fun q : Away p => n q)

def split (p : P) : Digits n ≃ Fin (n p+1) × D n p :=
  Equiv.piSplitAt p (fun q => Fin (n q+1))

def lift (p : P) (S : Finset (Away p)) : Finset P := S.map ⟨Subtype.val, Subtype.val_injective⟩

def drop (p : P) (S : Finset P) : Finset (Away p) := univ.filter (fun q => q.1 ∈ S)

omit [Fintype P] [DecidableEq P] in
theorem mem_lift (p : P) (S : Finset (Away p)) (q : Away p) :
    q.1 ∈ lift p S ↔ q ∈ S := by simp [lift]

theorem lift_drop (p : P) (S : Finset P) : lift p (drop p S) = S.erase p := by
  ext q
  by_cases h : q = p
  · subst q
    simp [lift,drop]
  · rw [show q ∈ lift p (drop p S) ↔ (⟨q,h⟩ : Away p) ∈ drop p S from
        mem_lift p (drop p S) ⟨q,h⟩]
    simp [drop,h]

theorem drop_lift (p : P) (S : Finset (Away p)) : drop p (lift p S) = S := by
  ext q
  simp [drop,mem_lift]

def side (p : P) (F : Finset (Finset P)) (b : Bool) : Finset (Finset (Away p)) :=
  (univ : Finset (Away p)).powerset.filter
    (fun S => (if b then insert p (lift p S) else lift p S) ∈ F)

theorem mem_side (p : P) (F : Finset (Finset P)) (b : Bool) (S : Finset (Away p)) :
    S ∈ side p F b ↔ (if b then insert p (lift p S) else lift p S) ∈ F := by
  simp [side]

private theorem append_drop (p : P) (S : Finset P) (b : Bool)
    (hb : decide (p ∈ S) = b) :
    (if b then insert p (lift p (drop p S)) else lift p (drop p S)) = S := by
  cases b <;> simp_all [lift_drop]

private theorem drop_append (p : P) (S : Finset (Away p)) (b : Bool) :
    drop p (if b then insert p (lift p S) else lift p S) = S := by
  cases b
  · exact drop_lift p S
  · ext q
    simp [drop, mem_lift,q.property]

variable {K : Type*} [Field K]

private theorem tensor_split (p : P) (S : Finset P) (x y : Fin (n p+1) × D n p) :
    tensor (fun q => (scaledProjector (n q) (decide (q ∈ S)) : Matrix _ _ K))
      ((split n p).symm x) ((split n p).symm y) =
    scaledProjector (n p) (decide (p ∈ S)) x.1 y.1 *
      tensor (fun q : Away p => scaledProjector (n q) (decide (q.1 ∈ S))) x.2 y.2 := by
  rw [tensor, ← mul_prod_erase univ _ (mem_univ p)]
  congr 1
  · simp [split,Equiv.piSplitAt]
  · unfold tensor
    let f (q : P) : K := scaledProjector (n q) (decide (q ∈ S))
      ((split n p).symm x q) ((split n p).symm y q)
    have h := (Finset.prod_subtype (p := fun q => q ≠ p) (F := (inferInstance : Fintype (Away p)))
      ((univ : Finset P).erase p) (by intro; simp) f)
    rw [h]
    apply prod_congr rfl
    intro q _
    simp [f,split,Equiv.piSplitAt,q.property]

private theorem side_sum (p : P) (F : Finset (Finset P)) (b : Bool)
    (x y : D n p) :
    (∑ S ∈ F with decide (p ∈ S) = b,
      tensor (fun q : Away p => (scaledProjector (n q) (decide (q.1 ∈ S)) : Matrix _ _ K)) x y) =
    ∑ S ∈ side p F b, tensor (fun q : Away p => scaledProjector (n q) (decide (q ∈ S))) x y := by
  refine Finset.sum_bij (fun S _ => drop p S) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hF,hb⟩ := mem_filter.mp hS
    rw [mem_side,append_drop p S b hb]
    exact hF
  · intro S hS T hT h
    have h₁ := append_drop p S b (mem_filter.mp hS).2
    have h₂ := append_drop p T b (mem_filter.mp hT).2
    rw [h,h₂] at h₁
    exact h₁.symm
  · intro T hT
    let S := if b then insert p (lift p T) else lift p T
    have hp : p ∉ lift p T := by simp [lift]
    refine ⟨S,mem_filter.mpr ⟨(mem_side p F b T).mp hT,?_⟩,drop_append p T b⟩
    cases b <;> simp [S,hp]
  · intro S _
    unfold tensor
    apply prod_congr rfl
    intro q _
    simp [drop]

theorem rank_block_mod (p : P) (F : Finset (Finset P))
    (hp : ((n p+1:ℕ):K) = 0)
    (hu : ∀ q : Away p, ((n q+1:ℕ):K) ≠ 0) :
    (BooleanProjector.BlockSum n F : Matrix _ _ K).rank =
      Fintype.card {x : D n p // (active (fun q : Away p => n q) x ∈ side p F false) ≠
        (active (fun q : Away p => n q) x ∈ side p F true)} := by
  have hEq : Matrix.reindex (split n p) (split n p) (BooleanProjector.BlockSum n F : Matrix _ _ K) =
      (localNumerator (fun q : Away p => n q) (side p F false) (side p F true) :
        Matrix (Fin (n p+1) × D n p) _ K) := by
    ext x y
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,BooleanProjector.BlockSum,
      Matrix.sum_apply,tensor_split,localNumerator,Matrix.sub_apply,allSlices]
    let f (S : Finset P) : K := tensor
      (fun q : Away p => scaledProjector (n q) (decide (q.1 ∈ S))) x.2 y.2
    change (∑ S ∈ F, scaledProjector (n p) (decide (p ∈ S)) x.1 y.1 * f S) = _
    have h (S : Finset P) : scaledProjector (n p) (decide (p ∈ S)) x.1 y.1 * f S =
        (if decide (p ∈ S) = false then f S else 0) - (if decide (p ∈ S) = true then f S else 0) := by
      by_cases hS : p ∈ S <;> simp [scaledProjector,hp,hS,allOnes]
    simp_rw [h]
    rw [sum_sub_distrib,← sum_filter,← sum_filter,side_sum n p F false,side_sum n p F true]
  rw [← Matrix.rank_reindex (split n p) (split n p),hEq]
  exact rank_localNumerator (K := K) _ 0 hu _ _


def intBlock (F : Finset (Finset P)) : Matrix (Digits n) (Digits n) ℤ :=
  ∑ S ∈ F, tensor (fun p i j =>
    if p ∈ S then (if i = j then (n p + 1 : ℤ) else 0) - 1 else 1)

theorem map_intBlock {K : Type*} [Field K] (F : Finset (Finset P)) :
    (intBlock n F).map (Int.castRingHom K) = BooleanProjector.BlockSum n F := by
  ext i j
  simp only [Matrix.map_apply, intBlock, BooleanProjector.BlockSum, Matrix.sum_apply, map_sum, tensor, map_prod]
  apply sum_congr rfl
  intro S _
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ S <;> by_cases h : i p = j p <;>
    simp [hp,h,scaledProjector,allOnes,smul_eq_mul]

theorem active_count (S : Finset P) :
    Fintype.card {x : Digits n // active n x = S} = ∏ p ∈ S, n p := by
  let d (p : P) := {i : Fin (n p+1) // (i ≠ 0) ↔ p ∈ S}
  have he (x : Digits n) : active n x = S ↔ ∀ p, x p ≠ 0 ↔ p ∈ S := by
    simp only [Finset.ext_iff,active,mem_filter,mem_univ,true_and]
  let e : {x : Digits n // active n x = S} ≃ (∀ p, d p) :=
    ⟨fun x p => ⟨x.1 p,(he x.1).mp x.2 p⟩,
      fun x => ⟨fun p => (x p).1,(he _).mpr fun p => (x p).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_pi]
  trans ∏ p, if p ∈ S then n p else 1
  swap
  · rw [← Finset.prod_filter]
    simp
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp]
    let e₁ : d p ≃ {i : Fin (n p+1) // i ≠ 0} := Equiv.subtypeEquivRight fun i => by simp [hp]
    let e₂ : Fin (n p) ≃ {i : Fin (n p+1) // i ≠ 0} :=
      ⟨fun i => ⟨i.succ, Fin.succ_ne_zero _⟩, fun i => i.1.pred i.2,
        fun i => by simp, fun i => Subtype.ext (Fin.succ_pred i.1 i.2)⟩
    rw [Fintype.card_congr (e₁.trans e₂.symm),Fintype.card_fin]
  · rw [ite_eq_right hp]
    let e₁ : d p ≃ {i : Fin (n p+1) // i = 0} := Equiv.subtypeEquivRight fun i => by simp [hp]
    let e₂ : {i : Fin (n p+1) // i = 0} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨0,rfl⟩, fun i => Subtype.ext i.2.symm, fun _ => rfl⟩
    rw [Fintype.card_congr (e₁.trans e₂),Fintype.card_unit]



theorem active_filter_count (f : Finset P → Prop) :
    Nat.card {x : Digits n // f (active n x)} =
      ∑ S ∈ (univ : Finset P).powerset.filter f, ∏ p ∈ S, n p := by
  let J := {S : Finset P // S ∈ (univ : Finset P).powerset.filter f}
  let e : {x : Digits n // f (active n x)} ≃ (Σ S : J, {x : Digits n // active n x = S.1}) :=
    ⟨fun x => ⟨⟨active n x.1,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),x.2⟩⟩,x.1,rfl⟩,
      fun x => ⟨x.2.1,x.2.2.symm ▸ (mem_filter.mp x.1.2).2⟩,
      fun _ => rfl, by rintro ⟨⟨S,hS⟩,x,hx⟩; change active n x = S at hx; subst S; rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [active_count]
  exact Finset.sum_coe_sort ((univ : Finset P).powerset.filter f) (fun S => ∏ p ∈ S, n p)

theorem rank_mod_weighted (p : P) (F : Finset (Finset P))
    (hp : ((n p+1:ℕ):K) = 0)
    (hu : ∀ q : Away p, ((n q+1:ℕ):K) ≠ 0) :
    (BooleanProjector.BlockSum n F : Matrix _ _ K).rank =
      ∑ T ∈ (univ : Finset (Away p)).powerset.filter
        (fun T => (lift p T ∈ F) ≠ (insert p (lift p T) ∈ F)), ∏ q ∈ T, n q := by
  rw [rank_block_mod n p F hp hu]
  trans ∑ T ∈ (univ : Finset (Away p)).powerset.filter
    (fun T => (T ∈ side p F false) ≠ (T ∈ side p F true)), ∏ q ∈ T, n q
  · rw [← Nat.card_eq_fintype_card]
    rw [active_filter_count (fun q : Away p => n q) (fun T => (T ∈ side p F false) ≠ (T ∈ side p F true))]
    congr 1
    ext T
    simp
  · simp only [mem_side,Bool.false_eq_true,ite_false,ite_true]

theorem diagonalize_blocks (F : Finset (Finset P)) :
    (BooleanProjector.BlockSum n F : Matrix _ _ K) * tensor (fun p => basis (n p)) =
      tensor (fun p => basis (n p)) * diagonal (fun b : Digits n =>
         if active n b ∈ F then ∏ p, ((n p+1:ℕ):K) else 0) := by
  unfold BooleanProjector.BlockSum
  rw [sum_mul]
  simp only [projector_diag,← mul_sum]
  apply congrArg (tensor (fun p => (basis (n p) : Matrix _ _ K)) * ·)
  ext x y
  simp only [Matrix.sum_apply,Matrix.diagonal_apply]
  by_cases h : x = y <;> simp [h,eq_comm]

theorem rank_blocks (F : Finset (Finset P)) (hu : ∀ p, ((n p+1:ℕ):K) ≠ 0) :
    (BooleanProjector.BlockSum n F : Matrix _ _ K).rank =
      ∑ S ∈ F, ∏ p ∈ S, n p := by
  let B : Matrix (Digits n) (Digits n) K := tensor (fun p => basis (n p))
  let C : Matrix (Digits n) (Digits n) K := tensor (fun p => invBasis (n p))
  let Z : Matrix (Digits n) (Digits n) K := BooleanProjector.BlockSum n F
  let w (b : Digits n) : K := if active n b ∈ F then ∏ p, ((n p+1:ℕ):K) else 0
  have hCB : C*B=1 := BooleanProjector.inv_eigen n hu
  have hBC : B*C=1 := mul_eq_one_comm.mp hCB
  have h : Z*B=B*diagonal w := diagonalize_blocks n F
  have eq₁ : Z = B * diagonal w * C := by rw [← h,mul_assoc,hBC,mul_one]
  have eq₂ : diagonal w = C * Z * B := by rw [mul_assoc,h,← mul_assoc,hCB,one_mul]
  have he : Z.rank = (diagonal w).rank := by
    apply le_antisymm
    · rw [eq₁]
      exact (rank_mul_le_left (B*diagonal w) C).trans (rank_mul_le_right B (diagonal w))
    · rw [eq₂]
      exact (rank_mul_le_left (C*Z) B).trans (rank_mul_le_right C Z)
  have hq : (∏ p, ((n p+1:ℕ):K)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => hu p
  have hw (b : Digits n) : w b ≠ 0 ↔ active n b ∈ F := by
    by_cases hf : active n b ∈ F
    · simp only [w,ite_eq_left hf,hf,iff_true]
      exact hq
    · simp [w,hf]
  rw [show (BooleanProjector.BlockSum n F : Matrix _ _ K) = Z from rfl,he,Matrix.rank_diagonal,
    Fintype.card_congr (Equiv.subtypeEquivRight hw)]
  trans ∑ S ∈ (univ : Finset P).powerset.filter (fun S => S ∈ F), ∏ p ∈ S, n p
  · rw [← Nat.card_eq_fintype_card]
    rw [active_filter_count n (fun S => S ∈ F)]
    congr 1
    ext T
    simp
  · simp

end
end Unity.BoundaryMatrix
