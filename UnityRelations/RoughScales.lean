module

public import UnityRelations.RoughBudget
public import UnityRelations.PrimeDivisor

@[expose] public section

/-! Explicit elementary inequalities used to instantiate the stage sampling,
recovery, and next-envelope estimates. -/
namespace Unity.RoughScales
open Real
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem eventual_scales (C : ℝ) :
    ∀ᶠ Y : ℝ in Filter.atTop, C+15 ≤ Y ∧ max 2 (5*C) ≤ log Y := by
  filter_upwards [Filter.eventually_ge_atTop (C+15),
    tendsto_log_atTop.eventually_ge_atTop (max 2 (5*C))] with Y h₁ h₂
  exact ⟨h₁,h₂⟩

theorem scales {C Y B H : ℝ} (hC : 0 ≤ C) (hY : C+15 ≤ Y)
    (hlog : max 2 (5*C) ≤ log Y) (hB : (log Y)^16 ≤ B)
    (hH : 1 ≤ H) (hHY : H^2 ≤ Y) :
    let K := Y*B
    let w := B^(1/3:ℝ)
    let δ := (B^4)⁻¹
    let τ := (K^80)⁻¹
    let ε := (K^20)⁻¹
    let σ := (K^200)⁻¹
    K ≤ δ*τ/(8*σ^2) ∧
    K ≤ δ*(ε/2)^2/(8*H^2*τ) ∧
    K ≤ δ*ε/(4*σ*H) ∧
    (1+4*exp (C*w))*exp (-K) ≤ exp (-10*B) ∧
    H*K^3*(3*ε+H*σ*K^3) < 1 ∧ 3*ε ≤ 1/2 ∧
    C*(log K+w) ≤ B^(2/3:ℝ) := by
  dsimp only
  let K := Y*B
  change K ≤ (B^4)⁻¹*(K^80)⁻¹/(8*((K^200)⁻¹)^2) ∧
    K ≤ (B^4)⁻¹*((K^20)⁻¹/2)^2/(8*H^2*(K^80)⁻¹) ∧
    K ≤ (B^4)⁻¹*(K^20)⁻¹/(4*(K^200)⁻¹*H) ∧
    (1+4*exp (C*B^(1/3:ℝ)))*exp (-K) ≤ exp (-10*B) ∧
    H*K^3*(3*(K^20)⁻¹+H*(K^200)⁻¹*K^3) < 1 ∧
    3*(K^20)⁻¹ ≤ 1/2 ∧ C*(log K+B^(1/3:ℝ)) ≤ B^(2/3:ℝ)
  have hY₂ : 2 ≤ Y := by linarith
  have hY₀ : 0 < Y := by linarith
  have hLY : 2 ≤ log Y := (le_max_left _ _).trans hlog
  have hLY₀ : 0 < log Y := by linarith
  have hB₁ : 1 ≤ B := (one_le_pow₀ (by linarith : 1 ≤ log Y) (n := 16)).trans hB
  have hB₀ : 0 < B := by linarith
  have hH₀ : 0 < H := by linarith
  have hBY : B ≤ K := le_mul_of_one_le_left hB₀.le (by linarith)
  have hYK : Y ≤ K := le_mul_of_one_le_right hY₀.le hB₁
  have hK₂ : 2 ≤ K := hY₂.trans hYK
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hHK : H ≤ K := by
    have he : H ≤ H^2 := by nlinarith [mul_nonneg hH₀.le (sub_nonneg.mpr hH)]
    exact he.trans (hHY.trans hYK)
  have hH₂K : H^2 ≤ K := hHY.trans hYK
  have hp (m n : ℕ) (hm : m ≤ n) : K^m ≤ K^n := pow_le_pow_right₀ hK₁ hm
  have hcoeff (m : ℕ) : (2:ℝ)^m ≤ K^m := pow_le_pow_left₀ (by norm_num) hK₂ _
  have hB₄ : B^4 ≤ K^4 := pow_le_pow_left₀ hB₀.le hBY 4
  have h₁ : K ≤ (B^4)⁻¹*(K^80)⁻¹/(8*((K^200)⁻¹)^2) := by
    have hh : 8*K*(B^4)*(K^80) ≤ K^400 := by
      calc
        _ ≤ (K^3)*K*(K^4)*(K^80) := by
          gcongr
          exact (by norm_num : (8:ℝ) ≤ 2^3).trans (hcoeff 3)
        _ = K^88 := by ring
        _ ≤ _ := hp _ _ (by decide)
    rw [show (B^4)⁻¹*(K^80)⁻¹/(8*((K^200)⁻¹)^2) =
      K^400/(8*(B^4)*(K^80)) by field_simp]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hh using 1; ring
  have h₂ : K ≤ (B^4)⁻¹*((K^20)⁻¹/2)^2/(8*H^2*(K^80)⁻¹) := by
    have hh : 32*K*(H^2)*(B^4)*(K^40) ≤ K^80 := by
      calc
        _ ≤ (K^5)*K*K*(K^4)*(K^40) := by
          gcongr
          exact (by norm_num : (32:ℝ) ≤ 2^5).trans (hcoeff 5)
        _ = K^51 := by ring
        _ ≤ _ := hp _ _ (by decide)
    rw [show (B^4)⁻¹*((K^20)⁻¹/2)^2/(8*H^2*(K^80)⁻¹) =
      K^80/(32*H^2*(B^4)*(K^40)) by field_simp; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hh using 1; ring
  have h₃ : K ≤ (B^4)⁻¹*(K^20)⁻¹/(4*(K^200)⁻¹*H) := by
    have hh : 4*K*H*(B^4)*(K^20) ≤ K^200 := by
      calc
        _ ≤ (K^2)*K*K*(K^4)*(K^20) := by
          gcongr
          exact (by norm_num : (4:ℝ) ≤ 2^2).trans (hcoeff 2)
        _ = K^28 := by ring
        _ ≤ _ := hp _ _ (by decide)
    rw [show (B^4)⁻¹*(K^20)⁻¹/(4*(K^200)⁻¹*H) =
      K^200/(4*H*(B^4)*(K^20)) by field_simp]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hh using 1; ring
  let w := B^(1/3:ℝ)
  have hw0 : 0 < w := rpow_pos_of_pos hB₀ _
  have hw3 : w^3 = B := by
    unfold w
    rw [← rpow_mul_natCast hB₀.le]
    norm_num
  have hlogW : log Y ≤ w := by
    have hp : (log Y)^3 ≤ w^3 := by
      rw [hw3]
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ log Y) (show (3:ℕ) ≤ 16 by decide)).trans hB
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hw0.le hp
  have hw1 : 1 ≤ w := by linarith
  have hwB : w ≤ B := by
    rw [← hw3]
    simpa using pow_le_pow_right₀ hw1 (show (1:ℕ) ≤ 3 by decide)
  have hTail : (1+4*exp (C*w))*exp (-K) ≤ exp (-10*B) := by
    have he : 1 ≤ exp (C*w) := by
      rw [← exp_zero]
      exact exp_le_exp.mpr (mul_nonneg hC hw0.le)
    have hFirst : 1+4*exp (C*w) ≤ 5*exp (C*w) := by linarith
    refine (mul_le_mul_of_nonneg_right hFirst (exp_pos _).le).trans ?_
    rw [← exp_log (by norm_num : (0:ℝ) < 5),← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have hlog5 : log (5:ℝ) ≤ 5 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
    have hCY : (C+15)*B ≤ K := mul_le_mul_of_nonneg_right hY hB₀.le
    have hCw : C*w ≤ C*B := mul_le_mul_of_nonneg_left hwB hC
    linarith only [hB₁,hlog5,hCY,hCw]
  have hrecover : H*K^3*(3*(K^20)⁻¹+H*(K^200)⁻¹*K^3) < 1 := by
    have h' : H*K^3*(3*(K^20)⁻¹+H*(K^200)⁻¹*K^3) ≤
        K*K^3*(3*(K^20)⁻¹+K*(K^200)⁻¹*K^3) := by
      gcongr
    refine h'.trans_lt ?_
    rw [show K*K^3*(3*(K^20)⁻¹+K*(K^200)⁻¹*K^3) =
        3*(K^16)⁻¹+(K^192)⁻¹ by field_simp]
    have hh := inv_anti₀ (pow_pos hK₀ 16) (hp 16 192 (by decide))
    have hs : (K^16)⁻¹ ≤ 1/8 := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ (pow_pos hK₀ _) (by norm_num)).mpr
        (by simpa using (by norm_num : (8:ℝ) ≤ 2^16).trans (hcoeff 16))
    linarith
  have hepsilon : 3*(K^20)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos hK₀ _) (by norm_num)).mpr
    norm_num
    exact (by norm_num : (6:ℝ) ≤ 2^20).trans (hcoeff 20)
  have hGrow : C*(log K+w) ≤ B^(2/3:ℝ) := by
    have he : B^(2/3:ℝ) = w^2 := by
      unfold w
      rw [← rpow_mul_natCast hB₀.le]
      norm_num
    rw [he]
    have hKw : log K+w ≤ 5*w := by
      have hWeq : log B = 3*log w := by rw [← hw3,log_pow]; norm_num
      unfold K
      rw [log_mul hY₀.ne' hB₀.ne', hWeq]
      have hl := log_le_sub_one_of_pos hw0
      linarith
    have hCw : 5*C ≤ w := ((le_max_right _ _).trans hlog).trans hlogW
    calc
      _ ≤ C*(5*w) := mul_le_mul_of_nonneg_left hKw hC
      _ = (5*C)*w := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hCw hw0.le]
  exact ⟨h₁,h₂,h₃,hTail,hrecover,hepsilon,hGrow⟩

/-- The actual natural cutoff meets the real stage hypotheses uniformly for
every admissible coefficient height. -/
theorem eventual_cutoff (C : ℝ) :
    ∀ᶠ h : ℕ in Filter.atTop,
      C+15 ≤ (PrimeDivisor.cutoff h : ℝ) ∧
      max 2 (5*C) ≤ log (PrimeDivisor.cutoff h : ℝ) ∧
      ∀ H : ℝ, 0 ≤ H → H ≤ (h:ℝ)*(log (h:ℝ))^3 → H^2 ≤ (PrimeDivisor.cutoff h : ℝ) := by
  have hlog : Filter.Tendsto (fun h : ℕ => log (h:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C+15),
    hlog.eventually_ge_atTop (max 3 (max 2 (5*C))),Filter.eventually_ge_atTop 2]
    with h hhC hL hh₂
  let Y := PrimeDivisor.cutoff h
  let L := log (h:ℝ)
  have hh2 : (2:ℝ) ≤ h := by exact_mod_cast hh₂
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hfloor := (RoughBudget.rough_cutoff_floor_bounds hh2 hL1).1
  change (h:ℝ)^2*L^50/2 ≤ (Y:ℝ) at hfloor
  have hy : (h:ℝ) ≤ Y := by
    have hp : (1:ℝ) ≤ L^50 := one_le_pow₀ hL1
    refine le_trans ?_ hfloor
    nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (h:ℝ)),
      mul_nonneg (show (0:ℝ) ≤ h by positivity) (show (0:ℝ) ≤ h-2 by linarith)]
  refine ⟨hhC.trans hy,((le_max_right _ _).trans hL).trans
    (log_le_log (by positivity) hy),?_⟩
  intro H hH hK
  refine (pow_le_pow_left₀ hH hK 2).trans ?_
  refine le_trans ?_ hfloor
  have hp : 2*L^6 ≤ L^50 := by
    have hp : 2 ≤ L^44 := by
      have h₂ := pow_le_pow_right₀ hL1 (show (1:ℕ) ≤ 44 by decide)
      rw [pow_one] at h₂
      exact hL2.trans h₂
    rw [show L^50 = L^44*L^6 by ring]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (h:ℝ))]

theorem B_of_stage {L x : ℝ} (hL : 0 < L) (hx : 16*log L ≤ x) :
    L^16 ≤ exp x := by
  have h := exp_le_exp.mpr hx
  rwa [show 16*log L = log (L^16) by simp [log_pow],exp_log (pow_pos hL 16)] at h

theorem next_B (x : ℝ) : (exp x)^(2/3:ℝ) = exp ((2/3:ℝ)*x) := by
  rw [rpow_def_of_pos (exp_pos x), log_exp, mul_comm]

end
end Unity.RoughScales
