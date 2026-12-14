module

public import UnityRelations.RoughRecords
public import UnityRelations.RoughScales
public import UnityRelations.RoughWalk

@[expose] public section

namespace Unity.RoughCost
open Real
noncomputable section
set_option maxHeartbeats 350000

/-- Uniform entropy budget for sparse packets on a C-envelope,
with the alphabet allowed to grow polynomially in K. -/
theorem sparse_packet {X Z : Type*} [Fintype X] [Fintype Z]
    {n k d : ℕ} {B K c : ℝ}
    (hB : 1 ≤ B) (_hK : 0 < K) (hlogK : 1 ≤ log K) (hlogKB : log K ≤ 2*B)
    (_hc : 0 ≤ c) (hm : 1 ≤ Fintype.card Z)
    (hmK : (Fintype.card Z : ℝ) ≤ K^d)
    (hX : (Fintype.card X : ℝ) ≤ n*exp B)
    (hk : (k:ℝ) ≤ c*n*log K/B^2) :
    (Nat.card (RoughRecords.Packet X Z k) : ℝ) ≤
      exp ((n:ℝ)*(1+c*(3+2*(d:ℝ)))*(log K/B)) := by
  let m := (Fintype.card Z : ℝ)
  let M := (Fintype.card X : ℝ)
  let z := exp (-B)/(m*B^2)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast hm
  have hm0 : 0 < m := by linarith
  have hB0 : 0 < B := by linarith
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := by
    unfold z
    apply (div_le_one (by positivity)).mpr
    have hExp : exp (-B) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    exact hExp.trans (one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hB))
  have hZ := RoughRecords.packet_bound_exp (X := X) (A := Z) k z hz hz1
  have he : log z = -B-log m-2*log B := by
    unfold z
    rw [log_div (exp_pos _).ne' (by positivity : m*B^2 ≠ 0),
      log_exp,log_mul hm0.ne' (by positivity),log_pow]
    push_cast
    ring
  have hmD : log m ≤ d*log K := by
    have h := log_le_log hm0 hmK
    rwa [log_pow] at h
  have hzB : -log z ≤ (3+2*(d:ℝ))*B := by
    have hb := log_le_sub_one_of_pos hB0
    have hp := mul_le_mul_of_nonneg_left hlogKB (show (0:ℝ) ≤ d by positivity)
    rw [he]
    linarith only [hmD,hb,hp]
  have hMb : M*m*z ≤ (n:ℝ)/B^2 := by
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hm0.le) hz.le
    refine ht.trans_eq ?_
    unfold z
    field_simp
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have hfirst : (n:ℝ)/B^2 ≤ (n:ℝ)*(log K/B) := by
    have hh : 1 ≤ log K*B := one_le_mul_of_one_le_of_one_le hlogK hB
    have h' : 1/B^2 ≤ log K/B := (div_le_div_iff₀ (pow_pos hB0 _) hB0).mpr (by
      have := mul_le_mul_of_nonneg_right hh hB0.le
      nlinarith only [this])
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ n by positivity)
  have hsecond : (k:ℝ)*(-log z) ≤ c*(3+2*(d:ℝ))*(n:ℝ)*(log K/B) := by
    refine (mul_le_mul_of_nonneg_left hzB (show (0:ℝ) ≤ k by positivity)).trans ?_
    have hp := mul_le_mul_of_nonneg_right hk (show 0 ≤ (3+2*(d:ℝ))*B by positivity)
    refine hp.trans_eq ?_
    field_simp
  refine hZ.trans (exp_le_exp.mpr ?_)
  change M*m*z-(k:ℝ)*log z ≤ _
  rw [sub_eq_add_neg,← mul_neg]
  refine (add_le_add (hMb.trans hfirst) hsecond).trans_eq ?_
  ring

/-- For actual stage parameters the two simple logarithm hypotheses of
the packet bound hold. -/
theorem logarithms {Y B : ℝ} (hY : 0 < Y) (hL : 2 ≤ log Y)
    (hB : (log Y)^16 ≤ B) :
    0 < Y*B ∧ 1 ≤ log (Y*B) ∧ log (Y*B) ≤ 2*B := by
  have hL1 : 1 ≤ log Y := by linarith
  have hB1 : 1 ≤ B := (one_le_pow₀ hL1 (n:=16)).trans hB
  have hB0 : 0 < B := by linarith
  have hLB : log Y ≤ B := by
    have hp := pow_le_pow_right₀ hL1 (show (1:ℕ) ≤ 16 by decide)
    rw [pow_one] at hp
    exact hp.trans hB
  refine ⟨mul_pos hY hB0,?_⟩
  rw [log_mul hY.ne' hB0.ne']
  exact ⟨by linarith [log_nonneg hB1],by linarith [log_le_sub_one_of_pos hB0]⟩

/-- Public roots are chosen from a polynomial-size list; one power of K
in the packet fugacity pays for the sparsity scale H/D. -/
theorem public_packet {X Z : Type*} [Fintype X] [Fintype Z]
    {n k e d : ℕ} {K H D c : ℝ} (hK : 0 < K) (hlogK : 1 ≤ log K)
    (hH : 1 ≤ H) (hD : 0 < D) (hDK : D ≤ K)
    (_hc : 0 ≤ c) (hm : 1 ≤ Fintype.card Z)
    (hmK : (Fintype.card Z : ℝ) ≤ K^d)
    (hX : (Fintype.card X : ℝ) ≤ n*K^e)
    (hk : (k:ℝ) ≤ c*n*H/D) :
    (Nat.card (RoughRecords.Packet X Z k) : ℝ) ≤
      exp ((n:ℝ)*(1+c*((d:ℝ)+e+1))*(H*log K/D)) := by
  let m := (Fintype.card Z : ℝ)
  let M := (Fintype.card X : ℝ)
  let z := 1/(m*K^(e+1))
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast hm
  have hm0 : 0 < m := by linarith
  have hK1 : 1 ≤ K := by
    have h := exp_le_exp.mpr (show (0:ℝ) ≤ log K by linarith)
    simpa [exp_log hK] using h
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hK1))
  have hZ := RoughRecords.packet_bound_exp (X := X) (A := Z) k z hz hz1
  have he : -log z = log m+((e:ℝ)+1)*log K := by
    unfold z
    rw [log_div (by norm_num) (by positivity),log_one,zero_sub,neg_neg,log_mul hm0.ne' (by positivity),log_pow]
    push_cast
    ring
  have hmD : log m ≤ d*log K := by
    have h := log_le_log hm0 hmK
    rwa [log_pow] at h
  have he' : -log z ≤ ((d:ℝ)+e+1)*log K := by rw [he]; linarith only [hmD]
  have hMb : M*m*z ≤ (n:ℝ)/K := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX hm0.le) hz.le).trans_eq ?_
    unfold z
    rw [pow_succ]
    field_simp
  have hfirst : (n:ℝ)/K ≤ (n:ℝ)*(H*log K/D) := by
    have hh : 1 ≤ H*log K := one_le_mul_of_one_le_of_one_le hH hlogK
    have h' : 1/K ≤ H*log K/D := (div_le_div_iff₀ hK hD).mpr (by
      have := mul_le_mul_of_nonneg_right hh hK.le
      linarith only [this,hDK])
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ n by positivity)
  have hsecond : (k:ℝ)*(-log z) ≤ c*((d:ℝ)+e+1)*(n:ℝ)*(H*log K/D) := by
    refine (mul_le_mul_of_nonneg_left he' (show (0:ℝ) ≤ k by positivity)).trans ?_
    let z' := ((d:ℝ)+e+1)*log K
    have hz' : 0 ≤ z' := by unfold z'; positivity
    refine (mul_le_mul_of_nonneg_right hk hz').trans_eq ?_
    unfold z'
    ring
  refine hZ.trans (exp_le_exp.mpr ?_)
  change M*m*z-(k:ℝ)*log z ≤ _
  rw [sub_eq_add_neg,← mul_neg]
  exact (add_le_add (hMb.trans hfirst) hsecond).trans_eq (by ring)

/-- A bounded traversal word costs its length times log alphabet size.
The alphabet estimate includes the extra padding symbol. -/
theorem word {Z : Type*} [Fintype Z] {n k d : ℕ} {K H D c : ℝ}
    (hK : 0 < K) (hlogK : 1 ≤ log K) (_hH : 0 ≤ H) (_hD : 0 < D) (_hc : 0 ≤ c)
    (hA : (Fintype.card Z : ℝ)+1 ≤ 2*K^d)
    (hk : (k:ℝ) ≤ c*n*H/D) :
    (Nat.card {L : List Z // L.length ≤ k} : ℝ) ≤
      exp ((n:ℝ)*(c*((d:ℝ)+1))*(H*log K/D)) := by
  let m := (Fintype.card Z : ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  have ht : (Nat.card {L : List Z // L.length ≤ k} : ℝ) ≤ m^k := by
    unfold m
    exact_mod_cast (RoughWalk.word_bound (A := Z) k)
  refine ht.trans ?_
  rw [← exp_log (pow_pos hm k),log_pow]
  apply exp_le_exp.mpr
  have hlm : log m ≤ ((d:ℝ)+1)*log K := by
    have hp := log_le_log hm hA
    rw [log_mul (by norm_num) (pow_pos hK d).ne',log_pow] at hp
    have hh : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hp,hh,hlogK]
  refine (mul_le_mul_of_nonneg_left hlm (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
  ring


end
end Unity.RoughCost
