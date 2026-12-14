import UniformCount.TallyOuterSupport
import UniformCount.TallyOuterWorld
import UniformCount.EntropyLevels
import UniformCount.TallyAnchor

/-!
# Initial counting inequality in the finite shuffled model

In the terminal observation the anchor exposes all prefixes. The entropy
of these prefixes cancels the independent row bits in the chain rule.
The unused anchor permutation costs log₂(N!), so exactly k − 1 permutation
terms are left after cancellation.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset Real

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G]


/-- The final observations plus the source rows and the unused anchor
permutation determine the entire world, including the row prefixes. -/
theorem terminal_recovery [Mul G] [Nonempty S] [Nonempty G]
    (R C : Type) [Fintype R] [Fintype C] [Nonempty C]
    (a : K) (z : S → K → G)
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    (hc : Fintype.card R ≤ Fintype.card C) :
    bitLog (Fintype.card (World R K S G C)) ≤
      ent (univ : Finset (World R K S G C)) (obs a z) +
        bitLog (Fintype.card R).factorial + slotCount R K := by
  have h := ent_eq_bitLog_of_injOn
    (s := (univ : Finset (World R K S G C)))
    (augment_injective (R := R) (C := C) a z hz).injOn
  unfold augment at h
  rw [ent_pair, card_univ] at h
  have hp := cond_pair_le_add (univ : Finset (World R K S G C))
    (src a) (fun w => w.1.2.2 a) (obs a z)
  linarith only [h, hp, cond_src_le R C a z hc, anchor_permutation_cost R C a z]


variable [Mul G] [Nonempty S] [Nonempty G]

/-- Entropy inequality before cancelling the permutations. -/
theorem shuffle_count (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G)
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    (J : ℕ) (hR : Fintype.card R = 2 ^ J) :
    (Fintype.card R : ℝ) * logb 2 ((Fintype.card G : ℝ) * Fintype.card S) +
      (Fintype.card K : ℝ) * logb 2 ((Fintype.card R).factorial : ℝ) ≤
      slotCount R K * logb 2 (Fintype.card G : ℝ) +
        logb 2 ((Fintype.card R).factorial : ℝ) + slotCount R K +
        slotCount R K * (∑ j ∈ range J, rate R a z j) := by
  have hc : Fintype.card R ≤ Fintype.card (Word J) := by rw [hR, card_word]
  have ht := terminal_recovery R (Word J) a z hz hc
  rw [world_bits, obs_ent_eq_rates R a z J] at ht
  rw [show bitLog (Fintype.card R).factorial =
    logb 2 ((Fintype.card R).factorial : ℝ) from rfl] at ht
  linarith only [ht, shuffled_bits_le R (Word 0) a z]

/-- Inequality to use as the `count` field of an anchored experiment. -/
theorem anchor_count (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G)
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    (J : ℕ) (hR : Fintype.card R = 2 ^ J)
    (hupper : Fintype.card G ≤ 2 * Fintype.card R * Fintype.card K) :
    (Fintype.card R : ℝ) * logb 2 (Fintype.card S : ℝ) ≤
      ((Fintype.card K : ℝ) - 1) * Fintype.card R *
        logb 2 (3 * exp 1 * Fintype.card K) + slotCount R K +
        slotCount R K * (∑ j ∈ range J, rate R a z j) := by
  have hk : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨a⟩
  exact Tally.anchor_count_from_shuffle hk Fintype.card_pos Fintype.card_pos
    Fintype.card_pos rfl hupper (shuffle_count R a z hz J hR)

end UniformCount.Trial
