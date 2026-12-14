import UniformCount.TallyOuterMask

/-!
# A single remaining inequality for the root problem

The coefficient vector stays fixed within every trial. The dyadic row count,
cardinality of the root group, independence of the rotations and terminal
recovery are handled by the imported model. Only the scalar inequality
`RootRawMask t Q` is an input to the final transfer.
-/

noncomputable section
namespace UniformCount.Trial

open scoped Classical
open Finset Real

variable {t u : ℕ} {Q : ℝ}

/-- The remaining local estimate, with the dyadic experiment and all its
types specified. Only nonempty samples at orders divisible by the number
of columns are required. -/
def RootRawMask (t : ℕ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ acoef : Fin (n+1) → ℂ, (∀ i, acoef i ≠ 0) →
    ∀ m : ℕ, ∀ [NeZero m], ∀ [Nonempty (RootSolution acoef m)], n+1 ∣ m →
    ∀ J : ℕ, 2^J * (n+1) ≤ m → m < 2 * (2^J * (n+1)) →
    ∀ j : ℕ, t ≤ j → j < J →
      RawMask (Fin (2^J)) (Fin.last n) (rootZ acoef m) Q j

theorem RootRawMask.later {t' : ℕ} (h : RootRawMask t Q) (ht : t ≤ t') :
    RootRawMask t' Q := by
  intro n hn a ha m inst hS hm J hlo hhi j hj hj'
  exact h n hn a ha m hm J hlo hhi j (ht.trans hj) hj'

theorem RootRawMask.mono {Q' : ℝ} (h : RootRawMask t Q) (hQ : Q ≤ Q') :
    RootRawMask t Q' := by
  intro n hn a ha m inst hS hm J hlo hhi j hj hj'
  exact (h n hn a ha m hm J hlo hhi j hj hj').mono hQ

/-- The corresponding estimate for an arbitrary group of rotated rows.
The parameter u allows the numerical specialization to reuse the same proof. -/
theorem count_of_rawMask {R K S G : Type}
    [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Mul G]
    [Nonempty R] [Nonempty S] [Nonempty G]
    {a : K} {z : S → K → G} {J : ℕ}
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    (hR : Fintype.card R = 2 ^ J)
    (hupper : Fintype.card G ≤ 2 * Fintype.card R * Fintype.card K)
    (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (hu : (750000 : ℝ) + 3 * t ≤ 800000 + 3 * u)
    (hstep : ∀ j, t ≤ j → j < J → RawMask R a z Q j) :
    Fintype.card S ≤ (Fintype.card K).factorial * 2 ^ ((1000000 + 3 * u) * Fintype.card K) := by
  have hk : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨a⟩
  exact Tally.count_of_anchor_log_at (t := u) hk Fintype.card_pos rfl
    (anchor_count R a z hz J hR hupper) ((rate_sum_of_rawMask ht hQ hstep).le.trans hu)

/-- The exact finite root groups and row counts used in the transfer. -/
theorem root_count_of_rawMask {n : ℕ} (hn : 1 ≤ n)
    (acoef : Fin (n+1) → ℂ) (ha : ∀ i, acoef i ≠ 0)
    (m : ℕ) [NeZero m] (hm : n+1 ∣ m)
    (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (hu : (750000 : ℝ) + 3 * t ≤ 800000 + 3 * u)
    (hstep : RootRawMask t Q) :
    Fintype.card (RootSolution acoef m) ≤
      (n+1).factorial * 2 ^ ((1000000 + 3 * u) * (n+1)) := by
  by_cases hp : 0 < Fintype.card (RootSolution acoef m)
  · have hS : Nonempty (RootSolution acoef m) := Fintype.card_pos_iff.mp hp
    obtain ⟨J, hlo, hhi⟩ :=
      exists_dyadic_rows (Nat.succ_pos n) (Nat.le_of_dvd (NeZero.pos m) hm)
    have hr : Nonempty (Fin (2^J)) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; positivity)
    have hupp : Fintype.card (rootsOfUnity m ℂ) ≤
        2 * Fintype.card (Fin (2^J)) * Fintype.card (Fin (n+1)) := by
      rw [card_roots, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact hhi.le
    have hc := count_of_rawMask (rootZ_injective acoef m) (Fintype.card_fin (2^J))
      hupp ht hQ hu (hstep n hn acoef ha m hm J hlo hhi)
    simpa only [Fintype.card_fin] using hc
  · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

private theorem uniform_of_root_rawMask_aux (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (hu : (750000 : ℝ) + 3 * t ≤ 800000 + 3 * u) (hstep : RootRawMask t Q) :
    Tally.UniformBound (2 ^ (1000000 + 3*u)) := by
  intro k hk a ha
  cases k with
  | zero => omega
  | succ n =>
    rw [← pow_mul]
    apply solutionSet_bound_multiples a _ (n+1) (Nat.succ_pos n)
    intro m inst hm
    exact root_count_of_rawMask (by omega) a ha m hm ht hQ hu hstep

/-- Uniform bound with an arbitrary fixed starting level. -/
theorem uniform_of_root_rawMask (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t)
    (hstep : RootRawMask t Q) : Tally.UniformBound (2 ^ (1000000 + 3*t)) :=
  uniform_of_root_rawMask_aux ht hQ (by linarith) hstep

/-- Explicit numerical version. -/
theorem uniform_of_root_rawMask26 (hQ : Q ≤ (2 : ℝ)^26)
    (hstep : RootRawMask 26 Q) : Tally.UniformBound (2 ^ 1000000) := by
  have h := uniform_of_root_rawMask_aux (u := 0) (by decide : 1 ≤ 26) hQ (by norm_num) hstep
  rw [Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- The starting index and the collision factor only need to be absolute. -/
theorem exists_uniform_of_root_rawMask (hstep : RootRawMask t Q) :
    ∃ C : ℕ, 0 < C ∧ Tally.UniformBound C := by
  obtain ⟨r, hr, hQ⟩ := Tally.exists_start Q
  have hm : 1 ≤ max t r := hr.trans (le_max_right _ _)
  have hQ' : Q ≤ (2 : ℝ)^(max t r) :=
    hQ.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  exact ⟨2 ^ (1000000 + 3 * max t r), by positivity,
    uniform_of_root_rawMask hm hQ' (hstep.later (le_max_left _ _))⟩

end UniformCount.Trial
