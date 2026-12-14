module

public import UnityRelations.CorrelationGinibre
public import Mathlib.Tactic.FieldSimp

/-!
# Independent copies of the signed geometric law
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G κ : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

/-- Label k is embedded into the k-th copy of the ambient group. -/
def tensorA (κ : Type*) (a : ι → G) (p : κ × ι) (k : κ) : G :=
  if k = p.1 then a p.2 else 0

def tensorT (κ : Type*) (t : ι → ℝ) (p : κ × ι) : ℝ := t p.2

theorem tensor_doubles (κ : Type*) (hd : Doubles G) : Doubles (κ → G) := by
  intro x y h
  exact funext fun i => hd (congrFun h i)

variable [Fintype κ]

theorem tensor_value (a : ι → G) (u : κ → Config ι) :
    value (tensorA κ a) (Function.uncurry u) = fun k => value a (u k) := by
  funext k
  unfold value
  rw [Fintype.sum_prod_type, Finset.sum_apply, sum_eq_single k]
  · simp [Finset.sum_apply, tensorA, Function.uncurry]
  · intro j _ hj
    simp [Finset.sum_apply, tensorA, Ne.symm hj]
  · simp

theorem tensor_weight (t : ι → ℝ) (u : κ → Config ι) :
    weight (tensorT κ t) (Function.uncurry u) = ∏ k, weight t (u k) := by
  unfold weight
  rw [Fintype.prod_prod_type]
  rfl

/-- Exact factorization on any finite power of the group. -/
theorem tensor_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (x : κ → G) : F (tensorA κ a) (tensorT κ t) x = ∏ k, F a t (x k) := by
  let w := fun k (u : Config ι) => if value a u = x k then weight t u else 0
  have hw (k : κ) (u : Config ι) : 0 ≤ w k u := by
    unfold w
    split
    · exact weight_nonneg ht u
    · exact le_rfl
  have hs (k : κ) : HasSum (w k) (F a t (x k)) :=
    (summable_restrict (summable_weight ht hlt) (fun u => value a u = x k)).hasSum
  rw [← (hasSum_pi hw hs).tsum_eq]
  unfold F
  rw [← (Equiv.curry κ ι (ℕ × ℕ)).symm.tsum_eq]
  refine tsum_congr fun u => ?_
  have he : (Equiv.curry κ ι (ℕ × ℕ)).symm u = Function.uncurry u := rfl
  rw [he, tensor_value,tensor_weight]
  simp only [w,Fintype.prod_ite_zero,funext_iff]

/-- Section 3, product correlation, obtained by applying the discrete
Ginibre inequality on two copies to the diagonal and antidiagonal. -/
theorem correlation (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) (x y : G) :
    (f a t x)^2 * (f a t y)^2 ≤ f a t (x+y) * f a t (x-y) := by
  let X : Bool → G := fun _ => x
  let Y : Bool → G := fun b => if b then y else -y
  have h := ginibre (tensorA Bool a) (t := tensorT Bool t)
    (fun i => ht i.2) (fun i => hlt i.2) (tensor_doubles Bool hd) X Y
  simp only [tensor_F a ht hlt, Fintype.prod_bool, X, Y, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false, F_neg, ← sub_eq_add_neg,
    sub_neg_eq_add] at h
  have hu : F a t x ^ 2 * F a t y ^ 2 ≤ F a t (x+y) * F a t (x-y) * F a t 0 ^ 2 := by
    linarith
  have h0 : 0 < F a t 0 := lt_of_lt_of_le zero_lt_one (one_le_F_zero a ht hlt)
  unfold f
  field_simp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hu

end Unity.Correlation
end
