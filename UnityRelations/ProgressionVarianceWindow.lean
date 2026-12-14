module

public import UnityRelations.ProgressionVarianceSum

/-! Translation by the lower corner of the square contributes a phase of
unit norm. Orthogonality in the initial term A then separates frequencies. -/

@[expose] public section
noncomputable section

open Finset

namespace Unity.ProgressionVariance

variable {m : ℕ} [NeZero m]

def amplitude (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (B C r : ZMod m) : ℂ :=
  coefficient f r * ψ (r * ((j₀ : ZMod m)*B + (k₀ : ZMod m)*C)) *
    kernel r T B * kernel r T C / (T : ℂ)^2

def centered (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (B C r : ZMod m) : ℂ :=
  if r = 0 then 0 else amplitude f T j₀ k₀ B C r

theorem point_character (r A B C : ZMod m) (j₀ k₀ j k : ℕ) :
    ψ (r * point A B C (j₀+j) (k₀+k)) =
      ψ (r * ((j₀ : ZMod m)*B + (k₀ : ZMod m)*C)) * ψ (r*A) *
        (ψ (r*B)^j * ψ (r*C)^k) := by
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [point, Nat.cast_add, nsmul_eq_mul]
  ring

theorem window_fourier (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (A B C : ZMod m) :
    window f T j₀ k₀ A B C = ∑ r, amplitude f T j₀ k₀ B C r * ψ (r*A) := by
  let g (r : ZMod m) (j k : Fin T) :=
    coefficient f r * ψ (r * point A B C (j₀+j.val) (k₀+k.val))
  calc
    _ = (∑ j, ∑ k, ∑ r, g r j k) / (T : ℂ)^2 := by
      simp only [window, g, inversion]
    _ = (∑ r, ∑ j, ∑ k, g r j k) / (T : ℂ)^2 := by
      apply congrArg (fun z : ℂ => z / (T : ℂ)^2)
      refine Eq.trans ?_ (sum_comm (f := fun j r => ∑ k, g r j k))
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      let c := coefficient f r * ψ (r * ((j₀ : ZMod m)*B + (k₀ : ZMod m)*C)) * ψ (r*A)
      have he : ∑ j, ∑ k, g r j k = c * (kernel r T B * kernel r T C) := by
        rw [kernel, kernel, sum_mul_sum]
        simp only [mul_sum]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        simp only [g, c, point_character]
        ring
      rw [he]
      unfold amplitude c
      ring

theorem amplitude_zero (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (hT : 0 < T) (B C : ZMod m) :
    amplitude f T j₀ k₀ B C 0 = avg f := by
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [amplitude, coefficient_zero, kernel, zero_mul, AddChar.map_zero_eq_one,
    one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

theorem centered_fourier (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (hT : 0 < T) (A B C : ZMod m) :
    window f T j₀ k₀ A B C - avg f =
      ∑ r, centered f T j₀ k₀ B C r * ψ (r*A) := by
  rw [window_fourier]
  calc
    _ = ∑ r, (amplitude f T j₀ k₀ B C r * ψ (r*A) - if r = 0 then avg f else 0) := by
      rw [sum_sub_distrib]
      simp
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r = 0
      · simp [hr, centered, amplitude_zero f T j₀ k₀ hT B C]
      · simp [hr, centered]

theorem centered_norm {r : ZMod m} (hr : r ≠ 0) (f : ZMod m → ℂ)
    (T j₀ k₀ : ℕ) (B C : ZMod m) :
    ‖centered f T j₀ k₀ B C r‖^2 =
    ‖coefficient f r‖^2 / (T : ℝ)^4 * (energy r T B * energy r T C) := by
  simp only [centered, ite_eq_right hr, amplitude, norm_div, norm_mul, ψ_norm, mul_one,
    norm_pow, Complex.norm_natCast, energy]
  ring

theorem parseval_window (f : ZMod m → ℂ) (T j₀ k₀ : ℕ) (hT : 0 < T) (B C : ZMod m) :
    (∑ A, ‖window f T j₀ k₀ A B C - avg f‖^2) =
      (m : ℝ) * ∑ r, ‖centered f T j₀ k₀ B C r‖^2 := by
  simp only [centered_fourier f T j₀ k₀ hT]
  exact orthogonal_energy id Function.injective_id (centered f T j₀ k₀ B C)

end Unity.ProgressionVariance
