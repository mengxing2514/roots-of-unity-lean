module

public import UnityRelations.ColourMertens
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! The prime-window parts of the compression. The reference cost does
not require a prime counting estimate in short intervals: weighted
Mertens applied at the two ends suffices. -/
namespace Unity.RoughPrimeBounds

open Finset Real Boundary
open scoped Classical BigOperators
noncomputable section

theorem theta_bound {F : Finset ℕ} {Y : ℝ}
    (hY : 0 ≤ Y) (hF : ∀ p ∈ F, p.Prime ∧ (p : ℝ) ≤ Y) :
    (∑ p ∈ F, log (p : ℝ)) ≤ log 4 * Y := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg
        (fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hY).mpr (hF p hp).2,(hF p hp).1⟩)
        (fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    _ = Chebyshev.theta Y := (Chebyshev.theta_eq_sum_primesLE Y).symm
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x hY

theorem modulus_bound {F : Finset ℕ} {Y : ℝ}
    (hY : 0 ≤ Y) (hF : ∀ p ∈ F, p.Prime ∧ (p : ℝ) ≤ Y) :
    ((∏ p ∈ F, p : ℕ) : ℝ) ≤ exp (log 4 * Y) := by
  have hp : (0 : ℝ) < (∏ p ∈ F, p : ℕ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hF p hp).1.pos)
  apply (log_le_iff_le_exp hp).mp
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hF p hp).1.ne_zero)]
  exact theta_bound hY hF

theorem reference_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : ℝ) (F : Finset ℕ), 2 ≤ A → A ≤ B →
      (∀ p ∈ F, p.Prime ∧ A < (p:ℝ) ∧ (p:ℝ) ≤ B) →
      (∑ p ∈ F, (p : ℝ)⁻¹) ≤ (log B - log A + C) / log A := by
  obtain ⟨C,hC,h⟩ := ColourMertens.log_prime_weight_bound
  refine ⟨2*C+log 2,by positivity,?_⟩
  intro A B F hA hB hF
  let L := ⌊A⌋₊
  let U := ⌊B⌋₊
  have hL : 2 ≤ L := (Nat.le_floor_iff (by linarith : 0 ≤ A)).mpr hA
  have hU : 2 ≤ U := (Nat.le_floor_iff (by linarith : 0 ≤ B)).mpr (hA.trans hB)
  have hLU : primesTo L ⊆ primesTo U := by
    intro p hp
    exact mem_primesTo.mpr ⟨(mem_primesTo.mp hp).1.trans (Nat.floor_mono hB),(mem_primesTo.mp hp).2⟩
  have hsub : F ⊆ primesTo U \ primesTo L := by
    intro p hp
    obtain ⟨hpp,hpa,hpb⟩ := hF p hp
    refine mem_sdiff.mpr ⟨mem_primesTo.mpr ⟨(Nat.le_floor_iff (by linarith : 0 ≤ B)).mpr hpb,hpp⟩,?_⟩
    intro e
    exact hpa.not_ge ((Nat.le_floor_iff (by linarith : 0 ≤ A)).mp (mem_primesTo.mp e).1)
  let w (p : ℕ) := log (p:ℝ) / ((p:ℝ)-1)
  have hlogA : 0 < log A := log_pos (by linarith)
  have htail : log A * (∑ p ∈ F, (p : ℝ)⁻¹) ≤ ∑ p ∈ primesTo U \ primesTo L, w p := by
    rw [mul_sum]
    refine (sum_le_sum (g := w) ?_).trans ?_
    · intro p hp
      obtain ⟨hpp,ha,hb⟩ := hF p hp
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hpp' : 0 < (p:ℝ) := by linarith
      calc
        _ ≤ log p * (p:ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (log_le_log (by linarith) ha.le) (by positivity)
        _ ≤ _ := by
          unfold w
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (log_nonneg (by linarith))
    · exact sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
        have hp' : (2:ℝ) ≤ p := by exact_mod_cast (mem_primesTo.mp (mem_sdiff.mp hp).1).2.two_le
        exact div_nonneg (log_nonneg (by linarith)) (by linarith))
  rw [sum_sdiff_eq_sub hLU] at htail
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hU' : 0 < (U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have hBL : log A - log 2 ≤ log L := by
    have hℓ : A ≤ 2 * (L:ℝ) := by
      have hs := Nat.lt_floor_add_one A
      have hb : (2:ℝ) ≤ L := by exact_mod_cast hL
      change A < (L:ℝ)+1 at hs
      linarith
    have h := log_le_log (by linarith : 0 < A) hℓ
    rw [log_mul (by norm_num) hL'.ne'] at h
    linarith
  have hBU : log U ≤ log B := log_le_log hU' (Nat.floor_le (by linarith))
  have q₁ := (abs_le.mp (h L hL)).1
  have q₂ := (abs_le.mp (h U hU)).2
  apply (le_div_iff₀ hlogA).mpr
  rw [mul_comm]
  dsimp [w] at htail
  linarith only [htail,q₁,q₂,hBL,hBU]

theorem gram_window :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 2 ≤ A → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ (p:ℝ) ≤ A) → euler F ≤ C*log A := by
  obtain ⟨C,hC,h⟩ := ColourMertens.euler_prefix_bound
  refine ⟨exp eulerMascheroniConstant + C/(log 2),by positivity,?_⟩
  intro A hA F hF
  let M := ⌊A⌋₊
  have hM : 2 ≤ M := (Nat.le_floor_iff (by linarith : 0 ≤ A)).mpr hA
  have hsub : F ⊆ primesTo M := fun p hp => mem_primesTo.mpr
    ⟨(Nat.le_floor_iff (by linarith : 0 ≤ A)).mpr (hF p hp).2,(hF p hp).1⟩
  have h₁ := euler_mono (fun p hp => (mem_primesTo.mp hp).2) hsub
  have h₂ := (abs_le.mp (h M hM)).2
  have hlog : log (M:ℝ) ≤ log A := log_le_log (by exact_mod_cast (show 0<M by omega))
    (Nat.floor_le (by linarith))
  have hlog2 : 0 < log (2:ℝ) := log_pos one_lt_two
  have hlogA : log (2:ℝ) ≤ log A := log_le_log two_pos hA
  have h₃ := mul_le_mul_of_nonneg_left hlog (exp_pos eulerMascheroniConstant).le
  have h₄ := mul_le_mul_of_nonneg_left hlogA (div_nonneg hC hlog2.le)
  rw [div_mul_cancel₀ C hlog2.ne'] at h₄
  rw [add_mul]
  linarith only [h₁,h₂,h₃,h₄]

end
end Unity.RoughPrimeBounds
