module

public import UnityRelations.HeightSupportBasic
public import UnityRelations.HeightModuli
public import UnityRelations.RowSampling
public import UnityRelations.VariableCounting
public import UnityRelations.RoughRowsTuple
public import UnityRelations.HeightLower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
## The short lengths in the height cutoff

Delete the last entry and divide by its negative coefficient. The other
entries now form an unordered row with rational target one. Restoring the
order of that row costs at most the factorial of its own length.
-/

@[expose] public section
noncomputable section
namespace Unity.HeightSupport
open Finset Real Module Submodule Unity.HeightModuli Unity.Variable Unity.PrimeProducts
open scoped Classical

private theorem small_ratio {P N : ℕ} (hN : 2 ≤ N) (hle : N ≤ P) :
    ((n P N * m P N * d P N : ℕ) : ℝ) / ((n P N * m P N * d P N).totient : ℝ)
      ≤ 20 * Real.exp 1 * Real.log (2 * (P : ℝ)) := by
  have hr := rho_mono (Set.Subset.refl (Set.univ : Set ℕ))
    (show (N : ℝ) ≤ P by exact_mod_cast hle)
  have hp : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hu := hr.trans (rho_upper Set.univ hp)
  rw [rho_eq_totient, primeSet_univ, Nat.floor_natCast] at hu
  rw [nmd_eq]
  exact hu

private theorem tail_row (P : ℕ) {k H : ℕ} {z : Fin (k+1) → ℂ}
    (hz : z ∈ Bounded H (k+1)) :
    RowSpace.Row (n P (k+1) * m P (k+1) * d P (k+1))
      (span ℚ ({1} : Set ℂ)) (VariableCounting.tail z) := by
  obtain ⟨hroot, L, hmap, hsum, hfree⟩ :=
    RoughRows.Valid.of_rational (n := n P (k+1) * m P (k+1)) (d := d P (k+1))
      (bounded_subset H _ hz) (HeightModuli.root P (Nat.succ_pos _) hz)
  exact ⟨hroot, L, hmap, by rw [hsum]; exact subset_span (Set.mem_singleton _), hfree⟩

theorem small_sample : ∃ C : ℝ, 1 ≤ C ∧ ∀ H P N : ℕ, 2 ≤ N → N ≤ P →
    ∀ F : Finset (Fin N → ℂ), (F : Set (Fin N → ℂ)) ⊆ Bounded H N →
      (F.card : ℝ) ≤ ((N-1).factorial : ℝ) * (C * Real.log (2 * P)) ^ (N-1) := by
  obtain ⟨C, hC, hrow⟩ := RowSampling.bound
  refine ⟨C ^ 2 * (20 * Real.exp 1), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr zero_le_one))
  intro H P N hN hle F hF
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  let M := n P (k+1) * m P (k+1) * d P (k+1)
  have hM : 0 < M := Nat.pos_of_ne_zero (nmd_squarefree P (k+1)).ne_zero
  let U := span ℚ ({1} : Set ℂ)
  have hU : finrank ℚ U = 1 := finrank_span_singleton (K := ℚ) (one_ne_zero : (1 : ℂ) ≠ 0)
  have hrows : ∀ S ∈ F.image VariableCounting.tail, S.card = k ∧ RowSpace.Row M U S := by
    intro S hS
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hS
    exact ⟨VariableCounting.tail_card z, tail_row P (hF hz)⟩
  have hr := hrow M hM U k _ hrows
  rw [hU] at hr
  have ho := VariableCounting.ordered F (fun _ h => (hF h).1)
  have hrho : (M : ℝ) / M.totient ≤ 20 * Real.exp 1 * log (2 * P) := small_ratio hN hle
  have hC' : C ^ (1 + k) ≤ (C ^ 2) ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have h₀ : 0 ≤ (M : ℝ) / M.totient := by positivity
  have hC0 := zero_le_one.trans hC
  have hbound := hr.trans (mul_le_mul hC' (pow_le_pow_left₀ h₀ hrho k)
    (pow_nonneg h₀ k) (by positivity))
  rw [← mul_pow, ← mul_assoc] at hbound
  rw [Nat.succ_sub_one]
  have ho' := (Nat.cast_le (α := ℝ)).mpr ho
  rw [Nat.cast_mul] at ho'
  exact ho'.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

theorem small : ∃ C : ℝ, 1 ≤ C ∧ ∀ H P N : ℕ, 2 ≤ N → N ≤ P →
    ((Bounded H N).ncard : ℝ) ≤ ((N-1).factorial : ℝ) *
      (C * Real.log (2 * P)) ^ (N-1) := by
  obtain ⟨C, hC, h⟩ := small_sample
  refine ⟨C, hC, fun H P N hN hP => ?_⟩
  have hf := HeightLower.bounded_finite H N
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact h H P N hN hP hf.toFinset (fun _ hz => hf.mem_toFinset.mp hz)

end Unity.HeightSupport
