module

public import UnityRelations.CyclotomicMixed
public import LrrCompat.AffineCount

@[expose] public section
namespace Unity.RoughRowBudget

open Real Finset
open QL QL.Euclid QL.ReverseMinkowski
open scoped BigOperators Classical
noncomputable section

theorem absolute_mixed :
    ∃ d : ℝ, 0 < d ∧ ∀ A K : ℝ, 2 ≤ A → 1 ≤ K →
      ∀ (H L : Finset ℕ),
      (∀ p ∈ H, p.Prime ∧ A*K^10 < (p:ℝ)) →
      (∀ p ∈ L, p.Prime ∧ (p:ℝ) ≤ A) →
      ∀ W ≤ CyclotomicMixed.mixed (BoundaryTransport.n H) (BoundaryTransport.n L),
        (d*K^5) ^ latticeRank W ≤ covolume W := by
  obtain ⟨c,hc,hh⟩ := CyclotomicLattice.high_relation_covol
  obtain ⟨C,hC,hl⟩ := CyclotomicProjected.low_covol
  let d := c * exp (-C/2) / 2
  refine ⟨d,by positivity,?_⟩
  intro A K hA hK H L hH hL W hW
  let B := A*K^10
  let N := ⌊B⌋₊
  let M := ⌊A⌋₊
  have hB : 2 ≤ B := by
    exact hA.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hK))
  have hN : 2 ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ B)).mpr (by norm_num; exact hB)
  have hM : 2 ≤ M := (Nat.le_floor_iff (by linarith : 0 ≤ A)).mpr (by norm_num; exact hA)
  have hNN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hH' (p : ℕ) (hp : p ∈ H) : p.Prime ∧ N < p := by
    refine ⟨(hH p hp).1,?_⟩
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ B)).trans_lt (hH p hp).2
  have hL' (p : ℕ) (hp : p ∈ L) : p.Prime ∧ p ≤ M :=
    ⟨(hL p hp).1,(Nat.le_floor_iff (by linarith : 0 ≤ A)).mpr (hL p hp).2⟩
  have hprod := CyclotomicMixed.mixed_covol_of_factors
    (BoundaryTransport.n H) (BoundaryTransport.n L)
    (fun q => by have := (hL _ q.property).1.two_le; dsimp [BoundaryTransport.n]; omega)
    (mul_pos hc (sqrt_pos.mpr hNN)) (exp_pos _)
    (hh N hN H hH') (hl L M hM hL') W hW
  have hsqrt : sqrt A * K^5 / 2 ≤ sqrt N := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [div_pow,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ A),Real.sq_sqrt hNN.le,← pow_mul]
    have h := Nat.lt_floor_add_one B
    change B < (N:ℝ)+1 at h
    norm_num
    change B / 4 ≤ _
    linarith
  have hm : exp (-C/2) / sqrt A ≤ exp (-(log (M:ℝ)+C)/2) := by
    have hlog := log_le_log hMM (Nat.floor_le (by linarith : 0 ≤ A))
    have hsq : sqrt A = exp (log A / 2) := by
      rw [sqrt_eq_rpow,rpow_def_of_pos (by linarith : 0 < A)]
      congr 1
      ring
    rw [hsq,← exp_sub]
    exact exp_le_exp.mpr (by linarith)
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans hprod
  calc
    d*K^5 = (c*(sqrt A*K^5/2))*(exp (-C/2)/sqrt A) := by
      dsimp [d]
      field_simp [sqrt_ne_zero'.mpr (by linarith : 0 < A)]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hc.le) hm (by positivity) (by positivity)

theorem gaussian_budget {d G : ℝ} (hd : 0 < d) (hG : 0 ≤ G) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ B Y H : ℝ, 1 ≤ B → 1 ≤ Y → H^2 ≤ Y →
      K₀ ≤ Y*B →
      ((Y*B)^2 ≤ d*(Y*B)^5) ∧
      π*H^2/(Y*B)^4 + G*exp B*exp (-π*(d*(Y*B)^5)^2/(200*(Y*B)^4)) ≤
        (π+G)/B^2 := by
  let g := π*d^2/200
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨max 1 (max (1/d) (3/g)),le_max_left _ _,?_⟩
  intro B Y H hB hY hH hbig
  let K := Y*B
  have hK₀ : 1 ≤ K := (le_max_left _ _).trans hbig
  have hK : 0 < K := by linarith
  have hBK : B ≤ K := by dsimp [K]; nlinarith only [mul_le_mul_of_nonneg_right hY (by linarith : 0 ≤ B)]
  have hY2 : Y ≤ K^2 := by
    have hh : Y ≤ K := le_mul_of_one_le_right (by linarith) hB
    nlinarith only [hh,mul_le_mul_of_nonneg_left hK₀ hK.le]
  have hl₁ : 1/d ≤ K := (le_max_right (1:ℝ) _).trans' (le_max_left _ _) |>.trans hbig
  have hl₃ : 3/g ≤ K := (le_max_right (1:ℝ) _).trans' (le_max_right _ _) |>.trans hbig
  change K^2 ≤ d*K^5 ∧ π*H^2/K^4 + G*exp B*exp (-π*(d*K^5)^2/(200*K^4)) ≤ _
  constructor
  · have hh := (div_le_iff₀ hd).mp hl₁
    have ht : K ≤ K^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hK₀ : 1 ≤ K^2) hK.le]
    have hx := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right ht hd.le))
      (show 0 ≤ K^2 by positivity)
    nlinarith only [hx]
  · have hA : (π*H^2)/K^4 ≤ π/B^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hb : B^2 ≤ K^2 := pow_le_pow_left₀ (by linarith) hBK _
      have hk := mul_le_mul (hH.trans hY2) hb (by positivity) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
    have hm : 3*K ≤ g*K^6 := by
      have hx := (div_le_iff₀ hg).mp hl₃
      have ht : K ≤ K^5 := by
        nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hK₀ : 1 ≤ K^4) hK.le]
      have hh := mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right ht hg.le)) hK.le
      nlinarith only [hh]
    have hE : -π*(d*K^5)^2/(200*K^4) = -g*K^6 := by dsimp [g]; field_simp
    have hlog : log B ≤ K := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hC : G*exp B*exp (-π*(d*K^5)^2/(200*K^4)) ≤ G/B^2 := by
      rw [hE,mul_assoc,← exp_add,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hG
      rw [← exp_log (show 0 < B^2 by positivity),← exp_neg,log_pow]
      exact exp_le_exp.mpr (by push_cast; linarith)
    rw [add_div]
    exact add_le_add hA hC

end
end Unity.RoughRowBudget
