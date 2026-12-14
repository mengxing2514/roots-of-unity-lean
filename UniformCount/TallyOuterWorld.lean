import UniformCount.FiniteEntropyCode
import Mathlib.Analysis.SpecialFunctions.Log.Base
import UniformCount.RootModelBase

/-! Recovery of a complete finite world at the terminal level. -/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset Real

variable {R K S G C : Type} [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]

theorem world_card (R K S G : Type) [Fintype R] [Fintype K] [Fintype S] [Fintype G] (J : ℕ) :
    Fintype.card (World R K S G (Word J)) =
      ((Fintype.card G * Fintype.card S) ^ Fintype.card R *
        (Fintype.card R).factorial ^ Fintype.card K) * (2 ^ J) ^ Fintype.card R := by
  rw [Fintype.card_prod, Fintype.card_fun (α := R) (β := Word J), card_word]
  simp only [Base, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, mul_pow]
  ring

theorem world_bits (R K S G : Type) [Fintype R] [Fintype K] [Fintype S] [Fintype G]
    [Nonempty S] [Nonempty G] (J : ℕ) :
    bitLog (Fintype.card (World R K S G (Word J))) =
      (Fintype.card R : ℝ) * logb 2 ((Fintype.card G : ℝ) * Fintype.card S) +
      (Fintype.card K : ℝ) * logb 2 ((Fintype.card R).factorial : ℝ) +
      (J : ℝ) * Fintype.card R := by
  rw [world_card]
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hf : 0 < ((Fintype.card R).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have ht : logb 2 2 = 1 := div_self (log_pos (by norm_num)).ne'
  rw [show ∀ n : ℕ, bitLog n = logb 2 (n : ℝ) from fun _ => rfl]
  push_cast
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, logb_pow, logb_pow, ht]
  ring

lemma ent_univ_le_bits {Ω α : Type} [Fintype Ω] [Fintype α] (x : Ω → α) :
    ent univ x ≤ bitLog (Fintype.card α) :=
  (ent_le_bitLog_image univ x).trans (bitLog_mono (card_le_univ _))

theorem shuffled_bits_le [Mul G] (R C : Type) [Fintype R] [Fintype C]
    (a : K) (z : S → K → G) :
    ent (univ : Finset (World R K S G C)) (shuffled a z) ≤
      slotCount R K * logb 2 (Fintype.card G : ℝ) := by
  refine (ent_univ_le_bits _).trans ?_
  rw [Fintype.card_fun, Fintype.card_prod, slotCount]
  rw [show ∀ n : ℕ, bitLog n = logb 2 (n : ℝ) from fun _ => rfl]
  rw [Nat.cast_pow, logb_pow, Nat.cast_mul]

lemma anchor_permutation_cost [Mul G] (R C : Type) [Fintype R] [Fintype C]
    (a : K) (z : S → K → G) :
    UniformCount.cond (univ : Finset (World R K S G C))
      (fun w => w.1.2.2 a) (obs a z) ≤ bitLog (Fintype.card R).factorial := by
  refine (cond_le_ent _ _ _).trans ((ent_univ_le_bits _).trans ?_)
  rw [Fintype.card_perm]

def augment [Mul G] (a : K) (z : S → K → G) (w : World R K S G C) :=
  ((src a w, w.1.2.2 a), obs a z w)

omit [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C] in
theorem augment_injective [Mul G] (a : K) (z : S → K → G)
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i)) :
    Function.Injective (augment (R := R) (C := C) a z) := by
  intro w w' h
  have he : obs a z w = obs a z w' := congrArg Prod.snd h
  have hs : src a w = src a w' := congrArg Prod.fst (congrArg Prod.fst h)
  have ha : w.1.2.2 a = w'.1.2.2 a := congrArg Prod.snd (congrArg Prod.fst h)
  exact Prod.ext (base_eq_of_shuffle_src a z hz (congrArg Prod.fst he) hs ha)
    (prefix_eq_of_obs_eq a z he)

end UniformCount.Trial
