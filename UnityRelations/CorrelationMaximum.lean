module

public import UnityRelations.CorrelationMass

/-!
# The largest coefficient occurs at the origin

Positive and negative labels form two independent copies of a
one-sided law. Their difference has an autocorrelation as its mass
function, so no torsion assumption is needed here.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

private def oneSideValue (a : ι → G) (u : ι → ℕ) : G :=
  ∑ i, (u i : ℤ) • a i

private def oneSideWeight (t : ι → ℝ) (u : ι → ℕ) : ℝ :=
  ∏ i, t i ^ u i

private def oneSideF (a : ι → G) (t : ι → ℝ) (x : G) : ℝ :=
  ∑' u : ι → ℕ, if oneSideValue a u = x then oneSideWeight t u else 0

private def joinSigns (ι : Type*) : ((ι → ℕ) × (ι → ℕ)) ≃ Config ι :=
  { toFun := fun z i => (z.1 i, z.2 i)
    invFun := fun u => (fun i => (u i).1, fun i => (u i).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem joinSigns_value (a : ι → G) (z : (ι → ℕ) × (ι → ℕ)) :
    value a (joinSigns ι z) = oneSideValue a z.1 - oneSideValue a z.2 := by
  simp [value, joinSigns, oneSideValue, sub_smul, sum_sub_distrib]

private theorem joinSigns_weight (t : ι → ℝ) (z : (ι → ℕ) × (ι → ℕ)) :
    weight t (joinSigns ι z) = oneSideWeight t z.1 * oneSideWeight t z.2 := by
  simp [weight, joinSigns, oneSideWeight, pow_add, prod_mul_distrib]

private theorem hasSum_autocorr (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (x : G) : HasSum (fun y => oneSideF a t (x + y) * oneSideF a t y) (F a t x) := by
  have hw (u : ι → ℕ) : 0 ≤ oneSideWeight t u :=
    prod_nonneg fun i _ => pow_nonneg (ht i) _
  have hs : Summable (oneSideWeight t) :=
    (hasSum_pi (w := fun i (n : ℕ) => t i ^ n) (fun i n => pow_nonneg (ht i) n)
      (fun i => hasSum_geometric_of_lt_one (ht i) (hlt i))).summable
  have hu (v : G) := (summable_restrict hs (fun u => oneSideValue a u = v)).hasSum
  have hn (v : G) (u : ι → ℕ) :
      0 ≤ if oneSideValue a u = v then oneSideWeight t u else 0 := by
    split
    · exact hw u
    · exact le_rfl
  have hr := (summable_restrict (summable_weight ht hlt)
    (fun z => value a z = x)).hasSum
  have hj := (joinSigns ι).hasSum_iff.mpr hr
  refine (hj.tsum_fiberwise (fun z => oneSideValue a z.2)).congr_fun fun y => ?_
  have hp := hasSum_pair (hu (x+y)) (hu y) (hn (x+y)) (hn y)
  refine hp.tsum_eq.symm.trans ?_
  rw [_root_.tsum_subtype]
  refine tsum_congr fun p => ?_
  by_cases hy : oneSideValue a p.2 = y
  · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hy,
      ite_true, Function.comp_apply, joinSigns_value, joinSigns_weight,
      sub_eq_iff_eq_add, ite_mul, zero_mul]
  · simp [Set.indicator,hy]

/-- The coefficient at zero dominates each coefficient, including on
finite groups and on arbitrary quotients. -/
theorem F_le_F_zero (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (x : G) : F a t x ≤ F a t 0 := by
  have hs := hasSum_autocorr a ht hlt 0
  simp only [zero_add] at hs
  have hx : HasSum (fun y => oneSideF a t (x + y) * oneSideF a t (x + y)) (F a t 0) :=
    (Equiv.addLeft x).hasSum_iff.mpr hs
  have h := hasSum_le (f := fun y => 2 * (oneSideF a t (x+y) * oneSideF a t y))
    (fun y => by nlinarith [sq_nonneg (oneSideF a t (x+y) - oneSideF a t y)])
    ((hasSum_autocorr a ht hlt x).mul_left 2) (hx.add hs)
  linarith

theorem f_le_one (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (x : G) : f a t x ≤ 1 :=
  (div_le_one (lt_of_lt_of_le zero_lt_one (one_le_F_zero a ht hlt))).mpr
    (F_le_F_zero a ht hlt x)

end Unity.Correlation
end
