import UniformCount.TallyOuterFlags
import UniformCount.TrialDecode

/-!
# Reduction to the expected number of wrong predictions

The slot decoder, its two deterministic mask bounds, the structural
partition charges and the first mask expectation all come from the model.
The remaining input is the expected number of prediction errors.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset

section Trial
variable {R K S G : Type} [Fintype R] [Nonempty R] [Fintype K] [Fintype S]
  [Nonempty S] [Fintype G] [Group G]
  {a : K} {z : S → K → G} {ρ : G →* ℂ} {acoef : K → ℂ}
  {j : ℕ} {Q : ℝ}

theorem RawMask.of_slot_counts
    (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) (hj : 1 ≤ j)
    (hfirst : predictedCount R a z j ≤ 7600 * (levelK R a z j + levelK R a z (j+1)))
    (herr : mean univ
      (errorCount a z ρ acoef : World R K S G (Word j) × (R → Bit) → ℝ) ≤
      3300 * levelK R a z j + Q / (2 : ℝ)^j * slotCount R K) :
    RawMask R a z Q j :=
  RawMask.of_slot_decoder hj (slot_decodes (R := R) (C := Word j) a z ρ acoef hz) hfirst herr

theorem RawMask.of_errorCount
    (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) (hj : 1 ≤ j)
    (herr : mean univ
      (errorCount a z ρ acoef : World R K S G (Word j) × (R → Bit) → ℝ) ≤
      3300 * levelK R a z j + Q / (2 : ℝ)^j * slotCount R K) :
    RawMask R a z Q j :=
  RawMask.of_slot_counts hz hj (predictedCount_le_levelK R a z j) herr

/-- Average over the world and fresh row bits. Specializing this definition
keeps all finite sample spaces identical to the ones used by the decoder. -/
def levelErrorCount (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ) (j : ℕ) : ℝ :=
  mean univ (errorCount a z ρ acoef : World R K S G (Word j) × (R → Bit) → ℝ)

theorem RawMask.of_levelErrorCount
    (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) (hj : 1 ≤ j)
    (herr : levelErrorCount R a z ρ acoef j ≤
      3300 * levelK R a z j + Q / (2 : ℝ)^j * slotCount R K) :
    RawMask R a z Q j :=
  RawMask.of_errorCount hz hj herr

end Trial

/-- The remaining assertion for actual roots. The constants t and Q are
chosen before every coefficient vector and common order. -/
def RootErrorBound (t : ℕ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ acoef : Fin (n+1) → ℂ, (∀ i, acoef i ≠ 0) →
    ∀ m : ℕ, ∀ [NeZero m], ∀ [Nonempty (RootSolution acoef m)], n+1 ∣ m →
    ∀ J : ℕ, 2^J * (n+1) ≤ m → m < 2 * (2^J * (n+1)) →
    ∀ j : ℕ, t ≤ j → j < J →
      levelErrorCount (Fin (2^J)) (Fin.last n) (rootZ acoef m) (rootHom m) acoef j ≤
      3300 * levelK (Fin (2^J)) (Fin.last n) (rootZ acoef m) j +
        Q / (2 : ℝ)^j * slotCount (Fin (2^J)) (Fin (n+1))

variable {t : ℕ} {Q : ℝ}

theorem RootErrorBound.later {t' : ℕ} (h : RootErrorBound t Q) (ht : t ≤ t') :
    RootErrorBound t' Q := by
  intro n hn a ha m inst hS hm J hlo hhi j hj hj'
  exact h n hn a ha m hm J hlo hhi j (ht.trans hj) hj'

theorem RootErrorBound.rawMask (h : RootErrorBound t Q) (ht : 1 ≤ t) :
    RootRawMask t Q := by
  intro n hn a ha m inst hS hm J hlo hhi j hj hj'
  exact RawMask.of_levelErrorCount (R := Fin (2^J)) (a := Fin.last n) (z := rootZ a m)
    (ρ := rootHom m) (acoef := a) (Q := Q) (rootZ_valid a m) (ht.trans hj)
    (h n hn a ha m hm J hlo hhi j hj hj')

theorem uniform_of_root_error (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (h : RootErrorBound t Q) : Tally.UniformBound (2 ^ (1000000 + 3*t)) :=
  uniform_of_root_rawMask ht hQ (h.rawMask ht)

theorem uniform_of_root_error26 (hQ : Q ≤ (2 : ℝ)^26)
    (h : RootErrorBound 26 Q) : Tally.UniformBound (2 ^ 1000000) :=
  uniform_of_root_rawMask26 hQ (h.rawMask (by decide))

theorem exists_uniform_of_root_error (h : RootErrorBound t Q) :
    ∃ C : ℕ, 0 < C ∧ Tally.UniformBound C :=
  exists_uniform_of_root_rawMask
    ((h.later (le_max_left t 1)).rawMask (le_max_right t 1))

end UniformCount.Trial
