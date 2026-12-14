module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset Real Filter
open scoped BigOperators Topology

namespace Unity.RoughBudget

noncomputable section

def term (L b x : ℝ) : ℝ := (L+x) * exp (-x/b)

theorem term_nonneg {L b x : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x) :
    0 ≤ term L b x := by unfold term; positivity

theorem term_antitone_from {L b x y : ℝ} (hb : 0 < b) (hxy : x ≤ y)
    (hLx : b ≤ L+x) : term L b y ≤ term L b x := by
  let t := (y-x)/b
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hb.le
  have ht' : b*t = y-x := by dsimp [t]; field_simp
  have hpos : 0 ≤ L+x := by linarith
  have hfac : L+y ≤ (L+x) * (1+t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hLx) ht]
  calc
    term L b y ≤ ((L+x)*(1+t)) * exp (-y/b) :=
      mul_le_mul_of_nonneg_right hfac (exp_pos _).le
    _ ≤ ((L+x) * exp t) * exp (-y/b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t] : 1 + t ≤ exp t) hpos)
        (exp_pos _).le
    _ = term L b x := by
      rw [term, mul_assoc, ← exp_add]
      congr 2
      dsimp [t]
      ring

theorem term_geometric {L b x : ℝ} (hL : 0 ≤ L) (hb : 0 < b)
    (hb3 : b ≤ 3) (hx : 12 ≤ x) :
    term L b ((3/2:ℝ)*x) ≤ term L b x / 2 := by
  have ha : 2 ≤ x/(2*b) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have he : 3 ≤ exp (x/(2*b)) := by
    linarith [add_one_le_exp (x/(2*b))]
  have hinv : exp (-(x/(2*b))) ≤ (1/3:ℝ) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hh : L + (3/2:ℝ)*x ≤ (3/2:ℝ)*(L+x) := by linarith
  have hs : -((3/2:ℝ)*x)/b = -x/b + -(x/(2*b)) := by ring
  rw [term, term, hs, exp_add]
  calc
    _ ≤ ((3/2:ℝ)*(L+x)) * (exp (-x/b) * exp (-(x/(2*b)))) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ ((3/2:ℝ)*(L+x)) * (exp (-x/b) * (1/3:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (exp_pos _).le)
        (mul_nonneg (by norm_num) (add_nonneg hL (by linarith)))
    _ = _ := by ring

private theorem sum_le_next (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < n, w i ≤ w (i+1)/2) (h0 : 0 ≤ w 0) :
    ∑ i ∈ range n, w i ≤ w n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [sum_range_succ]
    have hi := ih (fun i hi => hw i (by omega))
    have hn := hw n (by omega)
    linarith

private theorem sum_le_twice (w : ℕ → ℝ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i, i+1 < k → w i ≤ w (i+1)/2) (h0 : k ≠ 0 → 0 ≤ w 0)
    (last : ∀ i < k, w i ≤ M) :
    ∑ i ∈ range k, w i ≤ 2*M := by
  cases k with
  | zero => simp; linarith
  | succ n =>
    rw [sum_range_succ]
    have h := sum_le_next w n (fun i hi => hw i (by omega)) (h0 (by omega))
    have hn := last n (by omega)
    linarith

theorem one_cost {L : ℝ} (hL : 1 ≤ L) {x : ℝ} (hx : 16*log L ≤ x) :
    term L 1 x ≤ 17 / L^15 := by
  have hlog : 0 ≤ log L := log_nonneg hL
  have hb : 1 ≤ L+16*log L := by linarith
  have h := term_antitone_from (by norm_num : (0:ℝ) < 1) hx hb
  apply h.trans
  unfold term
  simp only [div_one]
  rw [exp_neg, show (16:ℝ) * log L = ((16:ℕ):ℝ) * log L by norm_num, exp_nat_mul,
    exp_log (by linarith : 0 < L)]
  have hl : log L ≤ L := by linarith [log_le_sub_one_of_pos (by linarith : 0 < L)]
  have hp : 0 < L := by linarith
  calc
    _ ≤ (17*L) * (L^16)⁻¹ := mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)
    _ = _ := by field_simp

theorem high_cost {L x : ℝ} (hL : 1 ≤ L) (hx : 3*L ≤ x) :
    term L 3 x ≤ 4*L * exp (-L) := by
  have hb : (3:ℝ) ≤ L+3*L := by linarith
  have h := term_antitone_from (by norm_num : (0:ℝ) < 3) hx hb
  refine h.trans_eq ?_
  unfold term
  rw [show -(3*L)/3 = -L by ring]
  ring

theorem sequence_sums (L x0 : ℝ) (k : ℕ) (x : ℕ → ℝ)
    (hLp : 0 < L) (hL : 1 ≤ log L) (h0 : 0 ≤ x0) (hx0 : x 0 = x0)
    (rec : ∀ i < k, x (i+1) = (2/3:ℝ)*x i)
    (valid : ∀ i < k, 16*log L ≤ x i) :
    (∑ i ∈ range k, term L 1 (x i)) ≤ 34/L^15 ∧
    (∑ i ∈ range k, (L+x i)*exp (-max L (x i/3))) ≤
      (8*L+12*L^2)*exp (-L) ∧ (k : ℝ) ≤ x0 := by
  have hL1 : 1 ≤ L := by
    by_contra! hh
    have hh' := log_lt_log hLp hh
    simp only [log_one] at hh'
    linarith
  have hpos (i : ℕ) (hi : i ≤ k) : 0 ≤ x i := by
    induction i with
    | zero => simpa only [hx0] using h0
    | succ i ih =>
      rw [rec i (by omega)]
      exact mul_nonneg (by norm_num) (ih (by omega))
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : x j ≤ x i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj' ih =>
      rw [rec j (by omega)]
      have h := hpos j (by omega)
      linarith [ih (by omega)]
  have hdecrease {i a : ℕ} (hi : i + a ≤ k) :
      (a : ℝ) ≤ x i - x (i+a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hj : i+a < k := by omega
      have hh := valid (i+a) hj
      have he := rec (i+a) hj
      push_cast
      rw [Nat.add_succ]
      linarith [ih (by omega)]
  have hf : (∑ i ∈ range k, term L 1 (x i)) ≤ 2*(17/L^15) := by
    apply sum_le_twice _ _ (by positivity)
    · intro i hi
      have hr := rec i (by omega)
      have hb := valid (i+1) hi
      have hr' : x i = (3/2:ℝ)*x (i+1) := by linarith
      rw [show term L 1 (x i) = term L 1 ((3/2:ℝ)*x (i+1)) from congrArg (term L 1) hr']
      exact term_geometric hLp.le (by norm_num) (by norm_num) (by linarith)
    · intro _
      exact term_nonneg hLp.le (hpos 0 (Nat.zero_le _))
    · intro i hi
      exact one_cost hL1 (valid i hi)
  have hex : ∃ n : ℕ, n = k ∨ x n ≤ 3*L := ⟨k,Or.inl rfl⟩
  let m := Nat.find hex
  have hm : m ≤ k := Nat.find_min' hex (Or.inl rfl)
  have hleft (i : ℕ) (hi : i < m) : 3*L < x i := by
    exact lt_of_not_ge fun hh => Nat.find_min hex hi (Or.inr hh)
  have hright (i : ℕ) (hi : m ≤ i) (hi' : i < k) : x i ≤ 3*L := by
    rcases Nat.find_spec hex with he | he
    · omega
    · exact (hmono m i hi hi'.le).trans he
  let v (i : ℕ) := (L+x i)*exp (-max L (x i/3))
  have hvleft (i : ℕ) (hi : i<m) : v i = term L 3 (x i) := by
    unfold v term
    rw [max_eq_right (by linarith [hleft i hi])]
    congr 2
    ring
  have hsumhigh : (∑ i ∈ range m, v i) ≤ 8*L*exp (-L) := by
    have h₁ := sum_congr rfl (fun i hi => hvleft i (mem_range.mp hi))
    rw [h₁]
    have h₂ : (∑ i ∈ range m, term L 3 (x i)) ≤ 2 * (4*L*exp (-L)) := by
      apply sum_le_twice _ _ (by positivity)
      · intro i hi
        have hr := rec i (by omega)
        have hb := valid (i+1) (by omega)
        have hr' : x i = (3/2:ℝ)*x (i+1) := by linarith
        rw [show term L 3 (x i) = term L 3 ((3/2:ℝ)*x (i+1)) from congrArg (term L 3) hr']
        exact term_geometric hLp.le (by norm_num) (by norm_num) (by linarith)
      · intro _
        exact term_nonneg hLp.le (hpos 0 (Nat.zero_le _))
      · intro i hi
        exact high_cost hL1 (hleft i hi).le
    linarith
  have hmidcount : ((k-m:ℕ):ℝ) ≤ 3*L := by
    by_cases he : m=k
    · simp [he]; linarith
    · have hxm := hright m le_rfl (by omega)
      have ht := hdecrease (i := m) (a := k-m) (by omega)
      rw [Nat.add_sub_of_le hm] at ht
      linarith [hpos k le_rfl]
  have hsummid : (∑ i ∈ range (k-m), v (m+i)) ≤ 12*L^2*exp (-L) := by
    calc
      _ ≤ ∑ i ∈ range (k-m), 4*L*exp (-L) := by
        apply sum_le_sum
        intro i hi
        have him := mem_range.mp hi
        have hxm := hright (m+i) (by omega) (by omega)
        unfold v
        rw [max_eq_left (by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = ((k-m:ℕ):ℝ) * (4*L*exp (-L)) := by simp
      _ ≤ (3*L) * (4*L*exp (-L)) := mul_le_mul_of_nonneg_right hmidcount (by positivity)
      _ = _ := by ring
  have htotal : (∑ i ∈ range k, v i) = (∑ i ∈ range m, v i) + ∑ i ∈ range (k-m), v (m+i) := by
    have hh := sum_range_add v m (k-m)
    rw [Nat.add_sub_of_le hm] at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · convert hf using 1; ring
  · change (∑ i ∈ range k, v i) ≤ _
    rw [htotal]
    nlinarith
  · have ht := hdecrease (i := 0) (a := k) (by simp)
    rw [zero_add,hx0] at ht
    linarith [hpos k le_rfl]

/-- The crudely logarithmic number of stages is still negligible, uniformly
in every n ≥ Y; no iterated-log calculus on the recursion is required. -/
theorem overhead_bound {b n Y x0 : ℝ}
    (hb : 0 ≤ b) (hY : 1 ≤ Y) (hn : Y ≤ n) (_hx : 0 ≤ x0)
    (hx0 : x0 ≤ b + log n) :
    x0 * (log (2*n) + log 2) / n ≤
      (b+4) * (2*log 2+4) * exp (-log Y/2) := by
  have hn1 : 1 ≤ n := hY.trans hn
  have hn0 : 0 < n := by linarith
  let z := log n
  have hz : 0 ≤ z := log_nonneg hn1
  have hlog2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hunit : 1 ≤ exp (z/4) := one_le_exp (by positivity)
  have hpow : z ≤ 4*exp (z/4) := by linarith [add_one_le_exp (z/4)]
  have hx' : x0 ≤ (b+4)*exp (z/4) := by
    nlinarith [mul_le_mul_of_nonneg_left hunit hb]
  have hy : log (2*n)+log 2 ≤ (2*log 2+4)*exp (z/4) := by
    rw [log_mul (by norm_num) hn0.ne']
    change log (2:ℝ)+z+log 2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hunit (by linarith : 0 ≤ 2*log (2:ℝ))]
  have hy0 : 0 ≤ log (2*n)+log 2 := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith
  calc
    _ ≤ (((b+4)*exp (z/4)) * ((2*log 2+4)*exp (z/4))) / n :=
      div_le_div_of_nonneg_right (mul_le_mul hx' hy hy0 (by positivity)) hn0.le
    _ = (b+4)*(2*log 2+4)*exp (-z/2) := by
      have hnz : n = exp z := (exp_log hn0).symm
      rw [hnz]
      have he : exp z ≠ 0 := (exp_pos z).ne'
      field_simp
      rw [pow_two, ← exp_add, ← exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact exp_le_exp.mpr (by linarith [log_le_log (show 0<Y by linarith) hn])

/-- Quantitative conversion for the exact powers used in Theorem 1.3.
The real Y may be the floor of h²(log h)^50. -/
theorem scale_majorants {h Y H : ℝ}
    (hh : 2 ≤ h) (hhlog : 2 ≤ log h) (hH : 0 ≤ H)
    (hHmax : H ≤ h*(log h)^3)
    (hYmin : h^2*(log h)^50/2 ≤ Y)
    (hYmax : Y ≤ h^2*(log h)^50) :
    let L := log Y
    34 / L^15 ≤ 34 / (log h)^15 ∧
    H * ((8*L+12*L^2)*exp (-L)) ≤ 65728 / (log h)^15 ∧
    exp (-L/2) ≤ 1 / (log h)^15 ∧
    H^2 * L^16 / Y ≤ (2*52^16) / (log h)^15 ∧
    exp (-L^16) ≤ 1 / (log h)^15 := by
  dsimp
  let x := log h
  let L := log Y
  have hx : 2 ≤ x := hhlog
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hyh : h ≤ Y := by
    refine le_trans ?_ hYmin
    have h50 : 1 ≤ x^50 := one_le_pow₀ hx1
    nlinarith [mul_le_mul_of_nonneg_left h50 (sq_nonneg h)]
  have hY0 : 0 < Y := hh0.trans_le hyh
  have hxL : x ≤ L := log_le_log hh0 hyh
  have hL0 : 0 < L := hx0.trans_le hxL
  have hL52 : L ≤ 52*x := by
    have hl := log_le_log hY0 hYmax
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hl
    push_cast at hl
    have hh' : log x ≤ x := by linarith [log_le_sub_one_of_pos hx0]
    nlinarith
  have hpow (a b : ℕ) (hab : a ≤ b) : x^a ≤ x^b := pow_le_pow_right₀ hx1 hab
  have hzero (n : ℕ) : 0 < x^n := pow_pos hx0 _
  have hLexp : exp (-L) = 1/Y := by rw [exp_neg, show L = log Y from rfl, exp_log hY0, one_div]
  have hA : 34 / L^15 ≤ 34 / x^15 :=
    div_le_div_of_nonneg_left (by norm_num) (hzero _) (pow_le_pow_left₀ hx0.le hxL _)
  have hB₀ : 8*L+12*L^2 ≤ 32864*x^2 := by
    have h := pow_le_pow_left₀ hL0.le hL52 2
    nlinarith [mul_le_mul_of_nonneg_right hx1 hx0.le]
  have hB : H * ((8*L+12*L^2)*exp (-L)) ≤ 65728/x^15 := by
    rw [hLexp]
    have hnum : H*(8*L+12*L^2) ≤ 32864*h*x^5 := by
      calc
        _ ≤ (h*x^3)*(32864*x^2) := mul_le_mul hHmax hB₀ (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ = (H*(8*L+12*L^2))/Y := by ring
      _ ≤ (32864*h*x^5)/Y := div_le_div_of_nonneg_right hnum hY0.le
      _ ≤ (32864*h*x^5)/(h^2*x^50/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hYmin
      _ = 65728/(h*x^45) := by field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (hzero _)
        exact (hpow 15 45 (by decide)).trans (le_mul_of_one_le_left (by positivity) hh1)
  have hC : exp (-L/2) ≤ 1/x^15 := by
    have hYpow : x^30 ≤ Y := by
      have hh' : 1 ≤ h^2/2 := by nlinarith
      calc
        _ ≤ x^50 := hpow 30 50 (by decide)
        _ ≤ x^50*(h^2/2) := le_mul_of_one_le_right (by positivity) hh'
        _ = h^2*x^50/2 := by ring
        _ ≤ _ := hYmin
    have hlogs := log_le_log (hzero 30) hYpow
    rw [log_pow] at hlogs
    push_cast at hlogs
    rw [one_div, ← exp_log (hzero 15), ← exp_neg, log_pow]
    push_cast
    exact exp_le_exp.mpr (by linarith)
  have hD : H^2 * L^16 / Y ≤ (2*52^16)/x^15 := by
    have hH2 := pow_le_pow_left₀ hH hHmax 2
    have hL16 := pow_le_pow_left₀ hL0.le hL52 16
    have hnum : H^2 * L^16 ≤ 52^16*h^2*x^22 := by
      calc
        _ ≤ (h*x^3)^2 * (52*x)^16 := mul_le_mul hH2 hL16 (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (52^16*h^2*x^22)/Y := div_le_div_of_nonneg_right hnum hY0.le
      _ ≤ (52^16*h^2*x^22)/(h^2*x^50/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hYmin
      _ = (2*52^16)/x^28 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (hzero 15) (hpow 15 28 (by decide))
  have hF : exp (-L^16) ≤ 1/x^15 := by
    have he : x^16 ≤ L^16 := pow_le_pow_left₀ hx0.le hxL _
    have hg : (15:ℝ) ≤ x^15 := (by norm_num : (15:ℝ) ≤ 2^15).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx _)
    have hi : 15*log x ≤ x^16 := by
      have hj : log x ≤ x := by linarith [log_le_sub_one_of_pos hx0]
      calc
        _ ≤ 15*x := by linarith
        _ ≤ x^15*x := mul_le_mul_of_nonneg_right hg hx0.le
        _ = _ := by ring
    rw [one_div, ← exp_log (hzero 15), ← exp_neg, log_pow]
    push_cast
    exact exp_le_exp.mpr (by linarith)
  exact ⟨hA,hB,hC,hD,hF⟩

/-- The logarithmic stage costs are exactly the stated costs in B coordinates. -/
theorem stage_identities {Y B : ℝ} (hY : 0 < Y) (hB : 0 < B) :
    term (log Y) 1 (log B) = log (Y*B)/B ∧
    (log Y+log B)*exp (-max (log Y) (log B/3)) =
      log (Y*B)/max Y (B ^ (1/3:ℝ)) := by
  rw [log_mul hY.ne' hB.ne']
  constructor
  · simp [term,exp_neg,exp_log hB,div_eq_mul_inv]
  · have hr : B ^ (1/3:ℝ) = exp (log B/3) := by
      rw [rpow_def_of_pos hB]
      congr 1
      ring
    rw [hr,exp_neg]
    by_cases h : log B/3 ≤ log Y
    · have hh : exp (log B/3) ≤ Y := by
        simpa only [exp_log hY] using exp_le_exp.mpr h
      rw [max_eq_left h, max_eq_left hh, exp_log hY, div_eq_mul_inv]
    · have h' : log Y ≤ log B/3 := le_of_not_ge h
      have hh : Y ≤ exp (log B/3) := by
        simpa only [exp_log hY] using exp_le_exp.mpr h'
      rw [max_eq_right h', max_eq_right hh]
      simp only [div_eq_mul_inv]

/-- The complete normalized cost from 16-log threshold iterations,
unscaled stage constants, and the final Gaussian cutoff. -/
theorem quantitative_budget {h Y H n b x0 : ℝ} (hh : 2 ≤ h) (hhlog : 3 ≤ log h)
    (hH : 0 ≤ H) (hHmax : H ≤ h*(log h)^3)
    (hYmin : h^2*(log h)^50/2 ≤ Y)
    (hYmax : Y ≤ h^2*(log h)^50) (hn : Y ≤ n)
    (hb : 0 ≤ b) (hx : 0 ≤ x0) (hx0 : x0 ≤ b+log n)
    (k : ℕ) (x : ℕ → ℝ) (hxzero : x 0 = x0)
    (rec : ∀ i < k, x (i+1) = (2/3:ℝ)*x i)
    (valid : ∀ i < k, 16*log (log Y) ≤ x i) :
    let L := log Y
    (∑ i ∈ range k, term L 1 (x i)) +
        H*(∑ i ∈ range k, (L+x i)*exp (-max L (x i/3))) +
        (k : ℝ)*(log (2*n)+log 2)/n + H^2*L^16/Y + exp (-L^16)
      ≤ (65763 + (b+4)*(2*log 2+4) + 2*52^16) / (log h)^15 := by
  dsimp
  have hh0 : 0 < h := by linarith
  have hyh : h ≤ Y := by
    have hx50 : (1:ℝ) ≤ (log h)^50 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hx50 (sq_nonneg h)]
  have hY1 : 1 ≤ Y := by linarith
  have hn0 : 0 < n := by linarith
  have hL : log h ≤ log Y := log_le_log hh0 hyh
  have hL0 : 0 < log Y := by linarith
  have hLL : 1 ≤ log (log Y) := by
    have he : exp 1 ≤ log Y := by linarith [Real.exp_one_lt_d9]
    simpa only [log_exp] using log_le_log (exp_pos 1) he
  obtain ⟨hf,hg,hk⟩ := sequence_sums (log Y) x0 k x hL0 hLL hx hxzero rec valid
  obtain ⟨hA,hB,hC,hD,hE⟩ := scale_majorants hh (by linarith) hH hHmax hYmin hYmax
  have hA' := hf.trans hA
  have hB' := (mul_le_mul_of_nonneg_left hg hH).trans hB
  have hoc : (k : ℝ)*(log (2*n)+log 2)/n ≤
      ((b+4)*(2*log 2+4)) / (log h)^15 := by
    have hn1 : 1 ≤ n := hY1.trans hn
    have hlog2n : 0 ≤ log (2*n)+log 2 :=
      add_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num))
    calc
      _ ≤ x0*(log (2*n)+log 2)/n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hlog2n) hn0.le
      _ ≤ (b+4)*(2*log 2+4)*exp (-log Y/2) := overhead_bound hb hY1 hn hx hx0
      _ ≤ ((b+4)*(2*log 2+4)) * (1 / (log h)^15) :=
        mul_le_mul_of_nonneg_left hC
          (by have := log_nonneg (show (1:ℝ) ≤ 2 by norm_num); positivity)
      _ = _ := by ring
  have hs₁ := add_le_add hA' hB'
  have hs₂ := add_le_add (add_le_add (add_le_add hs₁ hoc) hD) hE
  refine hs₂.trans_eq ?_
  ring

/-- Existence of the first small candidate list in logarithmic coordinates.
No quantitative root search is part of the stopping rule. -/
theorem stopping_path {L x0 : ℝ} (hL : 0 < log L) :
    ∃ k : ℕ, ∃ x : ℕ → ℝ, x 0 = x0 ∧
      (∀ i < k, x (i+1) = (2/3:ℝ)*x i) ∧
      (∀ i < k, 16*log L ≤ x i) ∧ x k < 16*log L := by
  let x (n : ℕ) := x0*(2/3:ℝ)^n
  have hh : |(2/3:ℝ)| < 1 := by norm_num
  have hl : Tendsto x atTop (𝓝 0) := by
    simpa [x] using
      (tendsto_const_nhds (x := x0)).mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hh)
  have hex : ∃ n : ℕ, x n < 16*log L :=
    (hl.eventually_lt_const (show (0:ℝ) < 16*log L by positivity)).exists
  let k := Nat.find hex
  refine ⟨k,x,by simp [x],?_,?_,Nat.find_spec hex⟩
  · intro i _
    simp only [x,pow_succ]
    ring
  · intro i hi
    exact le_of_not_gt (Nat.find_min hex hi)

theorem rough_cutoff_floor_bounds {h : ℝ} (hh : 2 ≤ h) (hl : 1 ≤ log h) :
    let W := h^2*(log h)^50
    W/2 ≤ (⌊W⌋₊ : ℝ) ∧ (⌊W⌋₊ : ℝ) ≤ W := by
  dsimp
  have hW : (2:ℝ) ≤ h^2*(log h)^50 := by
    have hlog := one_le_pow₀ hl (n:=50)
    nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg h)]
  have hnon : 0 ≤ h^2*(log h)^50 := by positivity
  have ht := Nat.lt_floor_add_one (h^2*(log h)^50)
  exact ⟨by linarith, Nat.floor_le hnon⟩

end
end Unity.RoughBudget
