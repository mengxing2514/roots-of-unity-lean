module

public import UnityRelations.HeavyRowsLp

@[expose] public section

noncomputable section
namespace Unity.HeavyRows

open Finset Filter
open scoped Classical

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {d p q l : ℕ}

/-- A frequent value has been translated to zero and the l exceptional
positions have been listed in an arbitrary fixed order. -/
def kernel (f : G → ℝ) (q l : ℕ) (x : G) (y : Fin l → Away G) : ℝ :=
  f x ^ (q - l) * ∏ j, f (x - (y j).val)

def profile (f : G → ℝ) (q : ℕ) {l : ℕ} (y : Fin l → Away G) : ℝ :=
  ∑' x : G, kernel f q l x y

theorem kernel_nonneg (hf : Normal f) (q l : ℕ) (x : G) (y : Fin l → Away G) :
    0 ≤ kernel f q l x y :=
  mul_nonneg (pow_nonneg (hf.nonneg x) _) (prod_nonneg fun _ _ => hf.nonneg _)

theorem profile_nonneg (hf : Normal f) (q : ℕ) (y : Fin l → Away G) :
    0 ≤ profile f q y := tsum_nonneg fun _ => kernel_nonneg hf _ _ _ _

theorem kernel_summable (hf : Normal f) (hl : l < q) (y : Fin l → Away G) :
    Summable fun x => kernel f q l x y := by
  refine Summable.of_nonneg_of_le (fun x => kernel_nonneg hf q l x y) ?_
    (hf.pow_summable (Nat.sub_pos_of_lt hl))
  intro x
  exact mul_le_of_le_one_right (pow_nonneg (hf.nonneg x) _)
    (prod_le_one₀ (fun j _ => hf.nonneg _) (fun j _ => hf.le_one _))

def charge (f : G → ℝ) (q p l : ℕ) (x : G) : ℝ :=
  f x ^ (q - l) *
    (if x = 0 then moment f p else 1 + moment f p) ^ ((l : ℝ) / p)

theorem charge_nonneg (hf : Normal f) (q p l : ℕ) (x : G) : 0 ≤ charge f q p l x := by
  have he := moment_nonneg hf p
  refine mul_nonneg (pow_nonneg (hf.nonneg _) _) (Real.rpow_nonneg ?_ _)
  split <;> positivity

theorem charge_summable (hf : Normal f) (hl : l < q) (p : ℕ) :
    Summable (charge f q p l) := by
  refine Summable.of_nonneg_of_le (charge_nonneg hf q p l) ?_
    ((hf.pow_summable (Nat.sub_pos_of_lt hl)).mul_right
      ((1 + moment f p) ^ ((l : ℝ) / p)))
  intro x
  unfold charge
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hf.nonneg x) _)
  have he := moment_nonneg hf p
  split
  · exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) (by positivity)
  · exact le_rfl

theorem charge_total (hf : Normal f) (hl : l < q) (p : ℕ) :
    ∑' x, charge f q p l x = moment f p ^ ((l : ℝ) / p) +
      moment f (q-l) * (1 + moment f p) ^ ((l : ℝ) / p) := by
  rw [(charge_summable hf hl p).tsum_eq_add_tsum_ite 0]
  have h0 : charge f q p l 0 = moment f p ^ ((l : ℝ)/p) := by
    simp [charge, hf.one]
  rw [h0]
  congr 1
  unfold moment
  rw [← tsum_mul_right]
  refine tsum_congr fun x => ?_
  by_cases hx : x = 0 <;> simp [charge, moment, hx]

/-- With x fixed, the exceptional labels vary independently. At x = 0
their arguments must avoid zero. Elsewhere one may sum over all labels. -/
theorem kernel_norm (hf : Normal f) (hp : 0 < p) (q l : ℕ) (x : G)
    (s : Finset (Fin l → Away G)) :
    (∑ y ∈ s, kernel f q l x y ^ p) ^ (1 / (p : ℝ)) ≤ charge f q p l x := by
  let m := if x = 0 then moment f p else 1 + moment f p
  have hm : 0 ≤ m := by
    have hx := moment_nonneg hf p
    unfold m
    split <;> positivity
  let g (z : Away G) := x - z.val
  have hg : Function.Injective g := by
    intro z w h
    exact Subtype.ext ((Equiv.subLeft x).injective h)
  have hcol (t : Finset (Away G)) : ∑ z ∈ t, f (g z) ^ p ≤ m := by
    unfold m
    split
    · next hx =>
      apply hf.sum_off hp t g hg
      intro z _
      apply sub_ne_zero.mpr
      rw [hx]
      exact z.property.symm
    · exact hf.sum_all hp t g hg
  have hprod := sum_product_le s (fun z => f (g z) ^ p)
    (fun z => pow_nonneg (hf.nonneg _) _) hcol
  apply (root_le_iff (sum_nonneg fun y _ => pow_nonneg (kernel_nonneg hf _ _ _ _) _)
    (charge_nonneg hf q p l x) hp).mpr
  have hpower : (m ^ ((l : ℝ) / p)) ^ p = m ^ l := by
    rw [← Real.rpow_mul_natCast hm, div_mul_cancel₀ _ (by positivity : (p : ℝ) ≠ 0),
      Real.rpow_natCast]
  change (∑ y ∈ s, kernel f q l x y ^ p) ≤ (f x ^ (q-l) * m ^ ((l : ℝ) / p)) ^ p
  rw [mul_pow, hpower]
  simp only [kernel, mul_pow, ← prod_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hprod (pow_nonneg (pow_nonneg (hf.nonneg x) _) _)

theorem heavy_summable (hf : Normal f) (hp : 0 < p) (hl : l < q) :
    Summable (fun y : Fin l → Away G => profile f q y ^ p) :=
  (tsum_minkowski hp (kernel f q l) (charge f q p l) (kernel_nonneg hf q l)
    (kernel_summable hf hl) (charge_nonneg hf q p l) (charge_summable hf hl p)
    (kernel_norm hf hp q l)).1

theorem heavy_nonneg (hf : Normal f) (q p l : ℕ) : 0 ≤ heavy f q p l :=
  tsum_nonneg fun y => pow_nonneg (profile_nonneg hf q y) _

/-- The p-norm bound for one fixed set of exceptional positions. -/
theorem minkowski (hf : Normal f) (hp : 0 < p) (hl : l < q) :
    heavy f q p l ^ (1 / (p : ℝ)) ≤ moment f p ^ ((l : ℝ)/p) +
      moment f (q-l) * (1 + moment f p) ^ ((l : ℝ)/p) := by
  rw [← charge_total hf hl p]
  exact (tsum_minkowski hp (kernel f q l) (charge f q p l) (kernel_nonneg hf q l)
    (kernel_summable hf hl) (charge_nonneg hf q p l) (charge_summable hf hl p)
    (kernel_norm hf hp q l)).2

end Unity.HeavyRows
end
