module

public import UnityRelations.AxisMassDefs
public import UnityRelations.CorrelationMoments

@[expose] public section

/-! The axis recursion on signed geometric masses. Tensoring rows and
taking differences against the zeroth row leaves exactly one free
translation variable in each fiber. -/

noncomputable section
namespace Unity.Correlation

open Unity.HeavyRows Finset
open scoped Classical

variable {ι G : Type*} [AddCommGroup G] {d : ℕ}

/-- The row differences determine a class modulo the diagonal. -/
def rowDiff (G : Type*) [AddCommGroup G] (d : ℕ) :
    (Fin (d + 1) → G) →+ (Fin d → G) where
  toFun z k := z k.succ - z 0
  map_zero' := by funext k; simp
  map_add' z w := by
    funext k
    exact (sub_add_sub_comm (z k.succ) (z 0) (w k.succ) (w 0)).symm

theorem axis_eq (a : ι → G) (d : ℕ) :
    axis a d = rowDiff G d ∘ tensorA (Fin (d + 1)) a := by
  funext ij k
  change _ = tensorA (Fin (d + 1)) a ij k.succ - tensorA (Fin (d + 1)) a ij 0
  by_cases h : ij.1 = k.succ <;> by_cases h' : ij.1 = 0 <;>
    simp [axis, tensorA, h, h', eq_comm]

/-- The negative of row zero parametrises the fiber. The sign is chosen
to match the arguments of the even kernel in the translated product. -/
def rowFiber (y : Fin d → G) : G ≃ {z // rowDiff G d z = y} where
  toFun x := ⟨fun j => labels y j - x, by
    funext k
    change (labels y k.succ - x) - (labels y 0 - x) = y k
    simp [labels]⟩
  invFun z := -(z.val 0)
  left_inv x := by simp [labels]
  right_inv z := by
    apply Subtype.ext
    funext j
    change labels y j - -(z.val 0) = z.val j
    cases j using Fin.cases with
    | zero => simp [labels]
    | succ k =>
      have h : z.val k.succ - z.val 0 = y k := congrFun z.property k
      simp [labels, ← h]

variable [Fintype ι] {t : ι → ℝ}

theorem axis_sum (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (y : Fin d → G) :
    F (axis a d) (axisT t d) y =
      ∑' x : G, ∏ j : Fin (d + 1), F a t (x - labels y j) := by
  have he := sum_event (tensorA (Fin (d + 1)) a) (t := tensorT (Fin (d + 1)) t)
    (fun ij => ht ij.2) (fun ij => hlt ij.2) (fun z => rowDiff G d z = y)
  have hf : F (axis a d) (axisT t d) y =
      ∑' z : {z // rowDiff G d z = y},
        F (tensorA (Fin (d + 1)) a) (tensorT (Fin (d + 1)) t) z.val := by
    rw [he, axis_eq]
    unfold F
    simp only [value_map]
    refine tsum_congr fun u => ?_
    by_cases hu : rowDiff G d (value (tensorA (Fin (d + 1)) a) u) = y <;>
      simp only [hu, ite_true, ite_false]
    rfl
  rw [hf, ← (rowFiber y).tsum_eq]
  apply tsum_congr
  intro x
  rw [tensor_F a ht hlt]
  apply prod_congr rfl
  intro j _
  change F a t (labels y j - x) = F a t (x - labels y j)
  rw [← neg_sub x (labels y j), F_neg]

/-- Raw mass at every axis point, before normalising at the origin. -/
theorem axis_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (y : Fin d → G) :
    F (axis a d) (axisT t d) y = (F a t 0) ^ (d + 1) * R (f a t) y := by
  have h0 : F a t 0 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_F_zero a ht hlt))
  rw [axis_sum a ht hlt, R, ← tsum_mul_left]
  apply tsum_congr
  intro x
  calc
    _ = ∏ j : Fin (d + 1), F a t 0 * f a t (x - labels y j) := by
      apply prod_congr rfl
      intro j _
      exact (mul_div_cancel₀ _ h0).symm
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem axis_R_zero (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) (d : ℕ) :
    R (f a t) (0 : Fin d → G) = 1 + moment (f a t) (d + 1) := by
  have hz (j : Fin (d + 1)) : labels (0 : Fin d → G) j = 0 := by
    cases j using Fin.cases <;> simp [labels]
  rw [R]
  simp only [hz, sub_zero, prod_const, card_univ, Fintype.card_fin]
  rw [(summable_pow_f a ht hlt (Nat.succ_pos d)).tsum_eq_add_tsum_ite 0, f_zero a ht hlt, one_pow]
  rfl

theorem axis_F_zero (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) (d : ℕ) :
    F (axis a d) (axisT t d) 0 =
      (F a t 0) ^ (d + 1) * (1 + moment (f a t) (d + 1)) := by
  rw [axis_F a ht hlt, axis_R_zero a ht hlt]

theorem axis_f (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) (y : Fin d → G) :
    f (axis a d) (axisT t d) y = R (f a t) y / (1 + moment (f a t) (d + 1)) := by
  have h0 : F a t 0 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_F_zero a ht hlt))
  rw [f, axis_F a ht hlt, axis_F_zero a ht hlt, mul_div_mul_left _ _ (pow_ne_zero _ h0)]

end Unity.Correlation
end
