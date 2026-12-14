module

public import UnityRelations.PrimeProductsBasic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single cutoff for the probe parameters

The small prime order has Euler ratio at most a constant times log P.
Use half of the exponent budget for the height and the fixed constants.
The inequality x ≤ exp x absorbs the logarithm in the other half.
-/
namespace Unity.ProbeScale
open Unity.PrimeProducts Real

private theorem parameter_le {P d q : ℕ} (hP : 2 ≤ P) (hd : Squarefree d)
    (hp : ∀ p ∈ d.primeFactors, p ≤ P) (hq : (q : ℝ) ≤ 3 * (d : ℝ) / d.totient) :
    (q : ℝ) ≤ 120 * Real.exp 1 * Real.log P := by
  have hs : d.primeFactors ⊆ primeSet Set.univ (P : ℝ) := by
    intro p h
    exact mem_primeSet.mpr ⟨Nat.prime_of_mem_primeFactors h,Set.mem_univ _,
      Nat.cast_le.mpr (hp p h)⟩
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hratio : (d : ℝ) / d.totient ≤ 20 * Real.exp 1 * Real.log (2*P) := by
    have he := euler_mono (primeSet_primes Set.univ (P : ℝ)) hs
    rw [euler_eq_totient (s := d.primeFactors) (fun _ h => Nat.prime_of_mem_primeFactors h),
      Nat.prod_primeFactors_of_squarefree hd] at he
    exact he.trans (rho_upper Set.univ (by linarith))
  have hlog : Real.log (2*(P : ℝ)) ≤ 2 * Real.log P := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith only [Real.log_le_log (by norm_num) hP']
  rw [mul_div_assoc] at hq
  linarith only [hq,hratio,mul_le_mul_of_nonneg_left hlog (Real.exp_pos 1).le]

theorem scale (C : ℕ) (hC : 1 ≤ C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ H P d q : ℕ, 1 ≤ H → (2*H)^K ≤ P →
      Squarefree d → (∀ p ∈ d.primeFactors, p ≤ P) →
      (q : ℝ) ≤ 3 * (d : ℝ) / d.totient → (C*(H*q))^C ≤ P := by
  let E := C*2
  have hE : 0 < E := by unfold E; omega
  have hE' : 0 < (E : ℝ) := by exact_mod_cast hE
  let D := (C : ℝ) * (120*Real.exp 1) * E
  obtain ⟨r,hD⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  let K := (r+1)*E
  have hK : 0 < K := Nat.mul_pos (Nat.succ_pos _) hE
  refine ⟨K,hK,?_⟩
  intro H P d q hH hcut hd hp hq
  have hP : 2 ≤ P := le_trans (by omega : 2 ≤ 2*H)
    ((Nat.le_self_pow hK.ne' _).trans hcut)
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hbase : D * H ≤ (2 * (H : ℝ))^(r+1) := by
    rw [pow_succ]
    exact mul_le_mul (hD.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) r))
      (by linarith) (Nat.cast_nonneg _) (by positivity)
  let x := Real.log P / E
  have hlog : Real.log P ≤ (E : ℝ) * Real.exp x := by
    rw [mul_comm]
    exact (div_le_iff₀ hE').mp (show x ≤ Real.exp x by linarith only [Real.add_one_le_exp x])
  have hx : Real.exp x ^ E = (P : ℝ) := by
    rw [← Real.exp_nat_mul,show (E : ℝ)*x = Real.log P from mul_div_cancel₀ _ hE'.ne',
      Real.exp_log hP']
  have hv : (C : ℝ) * ((H : ℝ)*q) ≤ (2 * (H : ℝ))^(r+1) * Real.exp x := by
    calc
      _ ≤ (C : ℝ) * ((H : ℝ) * (120*Real.exp 1*((E : ℝ)*Real.exp x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((parameter_le hP hd hp hq).trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = D * H * Real.exp x := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
  have hpow : ((C : ℝ) * ((H : ℝ)*q))^E ≤ (P : ℝ)^2 := by
    refine (pow_le_pow_left₀ (by positivity) hv E).trans ?_
    rw [mul_pow,hx,← pow_mul,sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcut :
      (2 * (H : ℝ))^K ≤ (P : ℝ)) hP'.le
  rw [show E = C*2 from rfl,pow_mul] at hpow
  have hfinal := (sq_le_sq₀ (by positivity) hP'.le).mp hpow
  exact_mod_cast hfinal

end Unity.ProbeScale
