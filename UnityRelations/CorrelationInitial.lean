module

public import UnityRelations.CorrelationMoments
public import UnityRelations.HeavyRowsBasic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Total mass and initial bounds for every positive moment
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset Unity.HeavyRows
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

theorem normal_f (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    Normal (f a t) :=
  ⟨f_nonneg a ht, f_zero a ht hlt, f_le_one a ht hlt, summable_f a ht hlt⟩

theorem tsum_f_le_tsum_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    ∑' x, f a t x ≤ ∑' x, F a t x := by
  refine (summable_f a ht hlt).tsum_le_tsum (fun x => ?_) (summable_F a ht hlt)
  exact div_le_self (F_nonneg a ht x) (one_le_F_zero a ht hlt)

private theorem inv_sq_le_exp {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1/2) :
    ((1-u)⁻¹)^2 ≤ Real.exp (4*u) := by
  have hp : 0 < 1-u := by linarith
  have hbound : (1-u)⁻¹ ≤ Real.exp (2*u) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
  rw [show 4*u = 2*u + 2*u by ring, Real.exp_add, ← pow_two]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hbound 2

theorem tsum_F_le_exp (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hh : ∀ i, t i ≤ 1/2) :
    (∑' x, F a t x) ≤ Real.exp (4 * ∑ i, t i) := by
  have hlt : ∀ i, t i < 1 := fun i => lt_of_le_of_lt (hh i) (by norm_num)
  rw [tsum_F a ht hlt, mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => inv_sq_le_exp (ht i) (hh i))

theorem tsum_f_le_exp (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hh : ∀ i, t i ≤ 1/2) :
    (∑' x, f a t x) ≤ Real.exp (4 * ∑ i, t i) := by
  have hlt : ∀ i, t i < 1 := fun i => lt_of_le_of_lt (hh i) (by norm_num)
  exact (tsum_f_le_tsum_F a ht hlt).trans (tsum_F_le_exp a ht hh)

theorem moment_mono (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    moment (f a t) s ≤ moment (f a t) r := by
  have hf := normal_f a ht hlt
  refine (hf.moment_summable (hr.trans_le hrs)).tsum_le_tsum (fun x => ?_)
    (hf.moment_summable hr)
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx,ite_false]
    exact pow_le_pow_of_le_one (hf.nonneg x) (hf.le_one x) hrs

theorem moment_le_pow_one {g : G → ℝ} (hf : Normal g) {p : ℕ} (hp : 0 < p) :
    moment g p ≤ moment g 1 ^ p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let z := fun x : G => if x = 0 then 0 else g x ^ 1
  have hz : Summable z := hf.moment_summable (p := 1) zero_lt_one
  have hn (x : G) : 0 ≤ z x := by
    unfold z
    split
    · exact le_rfl
    · exact pow_nonneg (hf.nonneg x) 1
  have hle (x : G) : z x ≤ moment g 1 := hz.le_tsum x (fun y _ => hn y)
  have he : moment g 1 ^ (k+1) = ∑' x, moment g 1 ^ k * z x := by
    rw [pow_succ,tsum_mul_left]
    rfl
  rw [he]
  refine (hf.moment_summable hp).tsum_le_tsum (fun x => ?_) (hz.mul_left _)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn x) (hle x) k) (hn x)
  by_cases hx : x = 0
  · simp [hx,z]
  · simp only [z,hx,ite_false,pow_one] at hh ⊢
    rw [pow_succ]
    exact hh

/-- The initial moment bound from the exact product of geometric series. -/
theorem moment_le_exp (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hh : ∀ i, t i ≤ 1/2)
    {p : ℕ} (hp : 0 < p) :
    moment (f a t) p ≤ (Real.exp (4 * ∑ i, t i) - 1)^p := by
  have hlt : ∀ i, t i < 1 := fun i => lt_of_le_of_lt (hh i) (by norm_num)
  have hf := normal_f a ht hlt
  have he := hf.full (p := 1) zero_lt_one
  simp only [pow_one] at he
  refine (moment_le_pow_one hf hp).trans (pow_le_pow_left₀ (moment_nonneg hf 1) ?_ _)
  linarith only [he,tsum_f_le_exp a ht hh]

end Unity.Correlation
end
