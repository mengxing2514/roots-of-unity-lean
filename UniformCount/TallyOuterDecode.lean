import UniformCount.TallyOuterLevelK
import UniformCount.TrialPartsLevel
import UniformCount.TrialDecodeDefs

/-!
# Decoder and expected mask sizes in the real trial

A decoder is enough once the two expected numbers of marked slots are
controlled. The quotient cost, both lengths and the entropy differences are
supplied by the model itself.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset

variable {K S G R : Type} [Fintype K] [Fintype S] [Fintype G] [Fintype R]
  [Nonempty R] [Nonempty S] [Nonempty G]

lemma card_slots (R K : Type) [Fintype R] [Fintype K] :
    (Fintype.card (R × K) : ℝ) = slotCount R K := by
  rw [Fintype.card_prod, Nat.cast_mul, slotCount]

/-- Direct decoder interface for the canonical quotient and next-bit map. -/
theorem RawMask.of_decodes [Mul G] {j : ℕ} {a : K} {z : S → K → G} {Q : ℝ}
    {x y : World R K S G (Word j) × (R → Bit) → R × K → Bool}
    {zero : World R K S G (Word j) × (R → Bit) → Fin (Fintype.card R) → Bool}
    {rep : World R K S G (Word j) × (R → Bit) → R × K → Bool}
    (hj : 1 ≤ j)
    (hdec : Tally.Decodes univ (next a) (fun p => obs a z p.1)
      (fun p => (partition a z p.1).res (next a p)) x y zero rep)
    (hfirst : mean univ (fun p => Tally.ones (x p)) ≤
      7600 * (levelK R a z j + levelK R a z (j+1)))
    (hsecond : mean univ (fun p => Tally.ones (y p)) ≤
      3300 * levelK R a z j + Q / (2 : ℝ)^j * slotCount R K) :
    RawMask R a z Q j := by
  apply RawMask.of_levelK hj
  rw [newEnt_eq_rate, add_sub_cancel_left]
  exact Tally.decoded_step univ_nonempty hdec (card_slots R K).le (card_slots R K).le
    (newEnt_eq_rate R a z j).symm (partitionResEnt_le_levelK R a z j) hfirst hsecond

/-- The same interface before averaging the deterministic mask estimates. -/
theorem RawMask.of_decodes_counts [Group G] {j : ℕ} {a : K} {z : S → K → G}
    {ρ : G →* ℂ} {acoef : K → ℂ} {Q : ℝ}
    {x y : World R K S G (Word j) × (R → Bit) → R × K → Bool}
    {zero : World R K S G (Word j) × (R → Bit) → Fin (Fintype.card R) → Bool}
    {rep : World R K S G (Word j) × (R → Bit) → R × K → Bool}
    (hj : 1 ≤ j)
    (hdec : Tally.Decodes univ (next a) (fun p => obs a z p.1)
      (fun p => (partition a z p.1).res (next a p)) x y zero rep)
    (hu : ∀ p, Tally.ones (x p) ≤
      (((partition a z p.1).parts \ predicted a z p.1).card : ℝ))
    (hv : ∀ p, Tally.ones (y p) ≤ errorCount a z ρ acoef p)
    (hfirst : mean univ (fun p : World R K S G (Word j) × (R → Bit) =>
      (((partition a z p.1).parts \ predicted a z p.1).card : ℝ)) ≤
      7600 * (levelK R a z j + levelK R a z (j+1)))
    (hsecond : mean univ
      (errorCount a z ρ acoef : World R K S G (Word j) × (R → Bit) → ℝ) ≤
      3300 * levelK R a z j + Q / (2 : ℝ)^j * slotCount R K) :
    RawMask R a z Q j := by
  exact RawMask.of_decodes hj hdec
    ((mean_mono (fun p _ => hu p)).trans hfirst)
    ((mean_mono (fun p _ => hv p)).trans hsecond)

end UniformCount.Trial
