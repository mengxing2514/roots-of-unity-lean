module

public import UnityRelations.HeavyRowsBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Finite sums of matrices of differences

The first column fixes the common translation. Each pair of a row tuple
and an anchored column tuple contributes exactly one matrix.
-/

noncomputable section
namespace Unity.MomentInduction.MatrixSum
open Unity.HeavyRows Finset
open scoped Classical

abbrev Mat (G : Type*) (q : ℕ) := Fin q → Fin q → G
abbrev Tuples (G : Type*) (d : ℕ) := (Fin d → G) × (Fin (d+1) → G)

variable {G : Type*} [AddCommGroup G] {q d : ℕ} {f : G → ℝ} {L : ℝ}

def matrix (z : Tuples G d) : Mat G (d+1) := fun i j => z.2 i - labels z.1 j

def Rect (Z : Mat G q) : Prop :=
  ∀ i j a b, Z i j = Z i b - Z a b + Z a j

def weight (f : G → ℝ) (Z : Mat G q) : ℝ := ∏ i, ∏ j, f (Z i j)

def cost (f : G → ℝ) (Z : Mat G q) : ℝ := ∑ i, ∑ j, -Real.log (f (Z i j))

theorem matrix_injective : Function.Injective (matrix (G := G) (d := d)) := by
  intro x y h
  have hx (i : Fin (d+1)) : x.2 i = y.2 i := by
    simpa only [matrix,labels_zero,sub_zero] using congrFun (congrFun h i) 0
  refine Prod.ext (funext fun j => ?_) (funext hx)
  have hj := congrFun (congrFun h 0) j.succ
  simpa only [matrix,labels_succ,hx,sub_right_inj] using hj

theorem matrix_rect (z : Tuples G d) : Rect (matrix z) := by
  intro i j a b
  unfold matrix
  rw [sub_sub_sub_cancel_right,sub_add_sub_cancel]

omit [AddCommGroup G] in
theorem weight_pos (hf : ∀ x, 0 < f x) (Z : Mat G q) : 0 < weight f Z :=
  prod_pos fun _ _ => prod_pos fun _ _ => hf _

omit [AddCommGroup G] in
theorem log_weight (hf : ∀ x, 0 < f x) (Z : Mat G q) :
    Real.log (weight f Z) = -cost f Z := by
  unfold weight cost
  rw [Real.log_prod (fun i _ => (prod_pos fun _ _ => hf _).ne')]
  simp only [sum_neg_distrib, neg_neg]
  exact sum_congr rfl fun i _ => Real.log_prod fun j _ => (hf _).ne'

theorem row_cost (nf : Normal f) (hf : ∀ x, 0 < f x)
    (hL : 0 ≤ L) (hV : ∀ x, x ≠ 0 → f x ≤ Real.exp (-L))
    {y : Fin d → G} (hy : Sparse y) (x : G) :
    ((d+1 : ℕ) : ℝ) * (L/4) ≤ ∑ j, -Real.log (f (x - labels y j)) := by
  have hr : ((d+1 : ℕ) : ℝ) ≤ 4 * ((exceptional y x).card : ℝ) := by
    have h := hy x
    exact_mod_cast (show d+1 ≤ 4 * (exceptional y x).card by omega)
  calc
    _ ≤ ((exceptional y x).card : ℝ) * L := by
      linarith only [mul_le_mul_of_nonneg_right hr hL]
    _ = ∑ _j ∈ exceptional y x, L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ exceptional y x, -Real.log (f (x - labels y j)) := by
      apply sum_le_sum
      intro j hj
      have hj' : labels y j ≠ x := (mem_filter.mp hj).2
      have he := (Real.log_le_iff_le_exp (hf _)).mpr (hV _ (sub_ne_zero.mpr hj'.symm))
      linarith only [he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => neg_nonneg.mpr (Real.log_nonpos (nf.nonneg _) (nf.le_one _)))

theorem matrix_cost (nf : Normal f) (hf : ∀ x, 0 < f x)
    (hL : 0 ≤ L) (hV : ∀ x, x ≠ 0 → f x ≤ Real.exp (-L))
    {z : Tuples G d} (hy : Sparse z.1) :
    ((d+1 : ℕ) : ℝ)^2 * (L/4) ≤ cost f (matrix z) := by
  have h := sum_le_sum (s := (univ : Finset (Fin (d+1))))
    (fun i _ => row_cost nf hf hL hV hy (z.2 i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq] at h
  exact h

end Unity.MomentInduction.MatrixSum
end
