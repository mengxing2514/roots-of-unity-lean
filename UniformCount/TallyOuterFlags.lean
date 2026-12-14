import UniformCount.TallyOuterPredict
import UniformCount.TrialDecodeFlags

/-! Interface between deterministic slot masks and the scalar one-step bound. -/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset

variable {R K S G : Type} [Fintype R] [Nonempty R] [Fintype K] [Fintype S]
  [Nonempty S] [Fintype G] [Group G]
  {a : K} {z : S → K → G} {ρ : G →* ℂ} {acoef : K → ℂ}
  {j : ℕ} {Q : ℝ}

/-- Both deterministic counts and the actual partition quotient are used. -/
theorem RawMask.of_slot_decoder
    {zero : World R K S G (Word j) × (R → Bit) → Fin (Fintype.card R) → Bool}
    {rep : World R K S G (Word j) × (R → Bit) → R × K → Bool}
    (hj : 1 ≤ j)
    (hdec : Tally.Decodes univ (next a) (fun p => obs a z p.1)
      (fun p => (partition a z p.1).res (next a p))
      (missedMask a z) (wrongMask a z ρ acoef) zero rep)
    (hfirst : predictedCount R a z j ≤ 7600 * (levelK R a z j + levelK R a z (j+1)))
    (herr : mean univ
      (errorCount a z ρ acoef : World R K S G (Word j) × (R → Bit) → ℝ) ≤
      3300 * levelK R a z j + Q / (2 : ℝ)^j * slotCount R K) :
    RawMask R a z Q j := by
  exact RawMask.of_decodes_counts hj hdec (missedMask_ones a z) (wrongMask_ones a z ρ acoef)
    ((mean_missed_eq_predictedCount R a z j).le.trans hfirst) herr

end UniformCount.Trial
