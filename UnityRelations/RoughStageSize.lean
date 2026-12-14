module

public import UnityRelations.RoughScales
public import UnityRelations.RoughCost

@[expose] public section
namespace Unity.RoughStageSize

open Real
noncomputable section

def radius (K : ℝ) : ℝ := 400*log K

def rootSize (B : ℝ) : ℝ := B^(1/3:ℝ)

def smallCut (Y B : ℝ) : ℝ := max Y (rootSize B)

theorem smallCut_le {Y B : ℝ} (hY : 1 ≤ Y) (hB : 1 ≤ B) :
    smallCut Y B ≤ Y*B := by
  refine max_le (le_mul_of_one_le_right (by linarith) hB) ?_
  exact ((rpow_le_rpow_of_exponent_le hB (show (1/3:ℝ) ≤ 1 by norm_num)).trans_eq
    (rpow_one B)).trans (le_mul_of_one_le_left (by linarith) hY)

theorem exp_radius {K : ℝ} (hK : 0 < K) (j : ℕ) :
    exp (2*((j:ℝ)*radius K)) = K^(800*j) := by
  rw [← exp_log (pow_pos hK (800*j)),log_pow]
  congr 1
  unfold radius
  push_cast
  ring

theorem exp_far {K : ℝ} (hK : 0 < K) : exp (-radius K/2) = (K^200)⁻¹ := by
  rw [← exp_log (pow_pos hK 200),← exp_neg,log_pow]
  congr 1
  unfold radius
  push_cast
  ring

theorem sparse_caps {B K n : ℝ} (hB : 1 ≤ B) (hBK : B ≤ K) (hlog : 1 ≤ log K)
    (hn : 0 ≤ n) {M : ℝ} (hM : M ≤ n * exp B) :
    4*(B^4)⁻¹*n ≤ 4*n*log K/B^2 ∧
    4*exp (-10*B)*M ≤ 4*n*log K/B^2 ∧
    n / K^3 ≤ 4*n*log K/B^2 := by
  have hK : 0 < K := by linarith
  have hb : 0 < B := by linarith
  have hln : 0 ≤ log K := by linarith
  have hq : 1/B^2 ≤ log K/B^2 := div_le_div_of_nonneg_right hlog (by positivity)
  have hh : 4*n / B^2 ≤ 4*n*log K/B^2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*n by positivity)
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (4*n)/(B^4) := by ring
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (show B^2 ≤ B^4 from pow_le_pow_right₀ hB (by decide))).trans hh
  · have he : exp (-9*B) ≤ (B^2)⁻¹ := by
      rw [← exp_log (pow_pos hb 2),← exp_neg,log_pow]
      have h := log_le_sub_one_of_pos hb
      exact exp_le_exp.mpr (by push_cast; linarith)
    calc
      _ ≤ 4*exp (-10*B)*(n*exp B) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 4*n*exp (-9*B) := by rw [show -9*B = -10*B+B by ring,exp_add]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*n)).trans (by
        rw [← div_eq_mul_inv]; exact hh)
  · have hk : B^2 ≤ K^3 := (pow_le_pow_left₀ hb.le hBK 2).trans
        (pow_le_pow_right₀ (by linarith) (show 2≤3 by decide))
    calc
      _ ≤ n/B^2 := div_le_div_of_nonneg_left hn (by positivity) hk
      _ ≤ 4*n/B^2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hh

theorem public_size {K B j bad e D u : ℝ} (hK : 2 ≤ K) (hBK : B ≤ K) (hB : 0 ≤ B)
    (hj : 1 ≤ j) (hbad : bad ≤ 4*j) (he : 0 ≤ e) (heK : e ≤ K)
    (hD : D ≤ K^800)
    (hu : u ≤ 1+bad+(4*j*(e*B^2))/((K^80)⁻¹)+j*D) : u ≤ j*K^1000 := by
  have h0 : 0 ≤ j := by linarith
  have hKp : 0 < K := by linarith
  have h1 : 1 ≤ K := by linarith
  have hb2 : B^2 ≤ K^2 := pow_le_pow_left₀ hB hBK _
  have hb : e*B^2 ≤ K^3 := by
    have h := mul_le_mul heK hb2 (sq_nonneg B) hKp.le
    nlinarith only [h]
  have h4 : 4 ≤ K^2 := by
    nlinarith only [mul_le_mul hK hK (by norm_num : 0 ≤ (2:ℝ)) hKp.le]
  have hterm : (4*j*(e*B^2))/((K^80)⁻¹) ≤ j*K^800 := by
    rw [div_inv_eq_mul]
    calc
      _ ≤ (K^2*j*K^3)*K^80 := by gcongr
      _ = j*K^85 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 85≤800)) h0
  have hsmall : 1+bad ≤ j*K^800 := by
    have h8 : (8:ℝ) ≤ K^3 := calc
      _ = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hK 3
    have hh := h8.trans (pow_le_pow_right₀ h1 (by decide : 3≤800))
    linarith only [hbad,mul_le_mul_of_nonneg_left hh h0,hj]
  have hh : 3*K^800 ≤ K^1000 := calc
    _ ≤ K^2*K^800 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = K^802 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide : 802≤1000)
  linarith only [hu,hterm,hsmall,mul_le_mul_of_nonneg_left hD h0,
    mul_le_mul_of_nonneg_left hh h0]

theorem next_size {K B j u w R S M : ℝ} (hK : 2 ≤ K) (hj : 1 ≤ j)
    (hu : u ≤ j*K^1000) (hw : w ≤ 16*j) (hR : 0 ≤ R) (hRb : R ≤ K^1600)
    (hS : 0 ≤ S) (hSB : S ≤ exp (log 4 * rootSize B))
    (hM : M ≤ (u+(w+1)*R)*S)
    (hsize : 2000*(log K+rootSize B) ≤ B^(2/3:ℝ)) (hB : 0 ≤ B) :
    M ≤ j*exp (B^(2/3:ℝ)) := by
  have hj0 : 0 ≤ j := by linarith
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hw1 : w+1 ≤ 17*j := by linarith
  have hU : u+(w+1)*R ≤ j*K^1605 := by
    have h₁ := pow_le_pow_right₀ hK1 (by decide : 1000≤1600)
    have h₂ := mul_le_mul hw1 hRb hR (by positivity : 0 ≤ 17*j)
    have h₃ : (18:ℝ) ≤ K^5 := (by norm_num : (18:ℝ) ≤ 2^5).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hK 5)
    have hh : 18*j*K^1600 ≤ j*K^1605 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hj0)
        (show 0 ≤ K^1600 by positivity)
      nlinarith only [h]
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ hj0,h₂,hh]
  have hlog : log K ≥ 0 := log_nonneg hK1
  have hroot : 0 ≤ rootSize B := rpow_nonneg hB _
  have hlog4 : log 4 ≤ 2000 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]
  calc
    _ ≤ _ := hM
    _ ≤ (j*K^1605)*exp (log 4 * rootSize B) := mul_le_mul hU hSB hS (by positivity)
    _ = j*exp (1605*log K+log 4*rootSize B) := by
      have hx : exp (1605*log K)=K^1605 := by
        have h := congrArg exp (log_pow K 1605)
        rw [exp_log (by positivity : 0 < K^1605)] at h
        exact h.symm
      rw [exp_add,hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hlog4 hroot,hlog]) hsize)) hj0

end
end Unity.RoughStageSize
