module

public import UnityRelations.EntropyGainRate
public import Mathlib.Data.Nat.Log

/-! Absolute scale selection. We allow any starting bound below the
explicit threshold and take q ≥ 2^16. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G] {ℓ : G → ℝ} {b : ℕ → ℝ}

/-- A budget of k doublings suffices whenever the initial rate times the
inverse guaranteed drop is at most k. -/
theorem scale_of_budget (gg : GGMT G) (hs : Energy ℓ)
    (profile : Profile ℓ b) (k : ℕ) (budget : (1 + 2 * incrementConstant) * b 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2^k ∧ b r ≤ 1 := by
  let a := 1 + 2 * incrementConstant
  have ha : 0 < a := by unfold a; linarith [incrementConstant_ge]
  by_contra! hno
  have big (i : ℕ) (hi : i ≤ k) : 1 < b (2^i) :=
    hno _ (Nat.one_le_pow i 2 (by decide)) (Nat.pow_le_pow_right (by decide) hi)
  have step (i : ℕ) (hi : i ≤ k) : a * b (2^i) + i ≤ a * b 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hii : i ≤ k := by omega
      have drop : 1 / a ≤ b (2^i) - b (2*2^i) :=
        rate_drop gg hs profile (Nat.one_le_pow i 2 (by decide)) (big i hii).le
      have hd := (div_le_iff₀ ha).mp drop
      rw [pow_succ', Nat.cast_succ]
      linarith only [hd, ih hii]
  have hk := step k le_rfl
  have hx : 0 < a * b (2^k) := mul_pos ha (zero_lt_one.trans (big k le_rfl))
  change a * b 1 ≤ (k : ℝ) at budget
  linarith only [hk, hx, budget]

/-- Enough powers of two fit below q/100, with half the logarithmic
budget left for the initial exponent. -/
theorem scale_budget (q : ℕ) (hq : 65536 ≤ q) :
    ∃ k : ℕ, 100 * 2^k ≤ q ∧ Real.log (2 * (q : ℝ)) ≤ 2 * k := by
  let m := Nat.log 2 q
  have hm : 16 ≤ m := Nat.le_log_of_pow_le (by decide) (show 2^16 ≤ q by exact hq)
  let k := m - 7
  have he : k + 7 = m := by unfold k; omega
  have hk : m + 2 ≤ 2 * k := by omega
  have hlo : 2^m ≤ q := Nat.pow_log_le_self _ (by omega)
  have hhi : q < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) q
  refine ⟨k, ?_, ?_⟩
  · rw [← he, pow_add] at hlo
    norm_num at hlo
    omega
  · have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have h2 : 2 * (q : ℝ) ≤ (2 : ℝ)^(m+2) := by
      rw [show m+2 = (m+1)+1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi.le) (by norm_num)
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hlog
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    refine hlog.trans ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_)
    rw [mul_one]
    exact_mod_cast hk

/-- The explicit version of the small-t assumption in the paper. -/
theorem select_scale (gg : GGMT G) (hs : Energy ℓ)
    (profile : Profile ℓ b) {q : ℕ} (hq : 65536 ≤ q)
    (initial : 2 * (1 + 2*incrementConstant) * b 1 ≤ Real.log (2 * (q : ℝ))) :
    ∃ r : ℕ, 1 ≤ r ∧ 100 * r ≤ q ∧ b r ≤ 1 := by
  obtain ⟨k, hk, hlog⟩ := scale_budget q hq
  obtain ⟨r, hr, hrk, hb⟩ := scale_of_budget gg hs profile k (by linarith only [initial, hlog])
  exact ⟨r, hr, (Nat.mul_le_mul_left 100 hrk).trans hk, hb⟩

variable [DecidableEq G] {S : Finset G} {p : G → ℝ}

theorem gain_at_scale (gg : GGMT G) (hs : Energy ℓ)
    {r q : ℕ} {a : ℝ} (mass : AffineMass ℓ r a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : 100 * r ≤ q) (h : Law S p) :
    gainConstant * (entropy S p - (q : ℝ) / 100 * mean S p ℓ) ≤ doubling S p := by
  have hc : 0 < incrementConstant := by linarith [incrementConstant_ge]
  have hr' : (r : ℝ) ≤ (q : ℝ) / 100 := by
    have hq : 100 * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr
    linarith
  have hcost := mul_le_mul_of_nonneg_right hr' (h.mean_nonneg (f := ℓ)
    (fun x _ => hs.nonneg x))
  have hi := increment gg mass ha h
  have hg : incrementConstant * (1+a) ≤ 2*incrementConstant := by
    linarith only [mul_le_mul_of_nonneg_left ha' hc.le]
  rw [gainConstant, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 2*incrementConstant)]
  linarith only [hi, hcost, mul_le_mul_of_nonneg_right hg h.doubling_nonneg]

/-- Uniform gain for every finitely supported law, including arbitrary
conditional distributions on positive-probability fibres. -/
theorem gain (gg : GGMT G) (hs : Energy ℓ)
    (profile : Profile ℓ b) {q : ℕ} (hq : 65536 ≤ q)
    (initial : 2 * (1 + 2*incrementConstant) * b 1 ≤ Real.log (2 * (q : ℝ))) (h : Law S p) :
    gainConstant * (entropy S p - (q : ℝ) / 100 * mean S p ℓ) ≤ doubling S p := by
  obtain ⟨r, hr, hrq, hb⟩ := select_scale gg hs profile hq initial
  exact gain_at_scale gg hs (profile.affine r hr) (profile.nonneg r hr) hb hrq h

theorem gain_of_list (gg : GGMT G) (hs : Energy ℓ)
    (profile : Profile ℓ b) {q : ℕ} (hq : 65536 ≤ q) {D t : ℝ}
    (initial : b 1 ≤ 4 * D * t * Real.log (2 * (q : ℝ)))
    (small : 8 * D * t * (1 + 2 * incrementConstant) ≤ 1) (h : Law S p) :
    gainConstant * (entropy S p - (q : ℝ) / 100 * mean S p ℓ) ≤ doubling S p := by
  have hc : 0 < 2 * (1 + 2 * incrementConstant) := by linarith [incrementConstant_ge]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hl : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  refine gain gg hs profile hq ?_ h
  linarith only [mul_le_mul_of_nonneg_left initial hc.le, mul_le_mul_of_nonneg_right small hl]

end Unity.EntropyGain
