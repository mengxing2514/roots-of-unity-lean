module

public import UnityRelations.EntropyGainGrid
public import UnityRelations.HeavyRowsBasic

/-! Inequality (9) on a finite set of actual matrices. No abstract entropy,
grid, reference-measure or conditional-copy hypotheses remain. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace Unity.EntropyGain

variable {Ω G : Type*} [AddCommGroup G] {f : G → ℝ} {q : ℕ}

theorem reference_order_pos (hq : 2 ≤ q) :
    0 < RectangleEntropy.momentOrder q theta := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have he : (1 : ℝ) ≤ (1 + theta / 32) * (q : ℝ) / 2 := by
    nlinarith only [hq', mul_nonneg theta_pos.le (Nat.cast_nonneg q)]
  exact Nat.le_floor (by simpa using he)

theorem reference_entropy {S : Finset Ω} {p : Ω → ℝ} (h : Law S p) (X : Ω → G)
    (nf : HeavyRows.Normal f) (hf : ∀ x, 0 < f x) {r : ℕ} (hr : 0 < r) :
    obs S p X ≤ (r : ℝ) * mean S p (fun x => -Real.log (f (X x))) +
      Real.log (1 + HeavyRows.moment f r) := by
  let ℓ (z : G) := -Real.log (f z)
  have hpos : 0 < 1 + HeavyRows.moment f r :=
    add_pos_of_pos_of_nonneg zero_lt_one (HeavyRows.moment_nonneg nf r)
  have hm : (∑ z ∈ support S X, Real.exp (-(r : ℝ) * ℓ z)) ≤
      Real.exp (Real.log (1 + HeavyRows.moment f r)) := by
    rw [Real.exp_log hpos, ← nf.full hr]
    refine le_trans (le_of_eq ?_) ((nf.pow_summable hr).sum_le_tsum (support S X)
      (fun z _ => pow_nonneg (nf.nonneg z) r))
    refine sum_congr rfl fun z _ => ?_
    unfold ℓ
    rw [neg_mul_neg, ← Real.log_pow, Real.exp_log (pow_pos (hf z) r)]
  have hb := (h.pushed X).gibbs ℓ _ (r : ℝ) hm
  rw [mean_push, add_comm] at hb
  exact hb

/-- Finite matrix entropy loss. Any faithful parametrization with the
rectangle identity and weight-preserving row and column actions suffices. -/
theorem matrix_bound [DecidableEq G] (hq : 2 ≤ q) (i₀ : Fin q)
    (S : Finset Ω) (p : Ω → ℝ) (Z : Ω → Fin q → Fin q → G) (h : Law S p)
    (inj : Set.InjOn Z S) (rect : MatrixIdentity S Z) (perm : MatrixSymmetry S p Z)
    (nf : HeavyRows.Normal f) (hf : ∀ x, 0 < f x)
    (hg : ForAllLaws (fun x => -Real.log (f x)) q) :
    let s := mean S p (fun x => -Real.log (f (Z x i₀ i₀)))
    let θ := gainConstant / (3 + gainConstant)
    let r := RectangleEntropy.momentOrder q θ
    entropy S p - (q : ℝ)^2 * s ≤
      2 * (q : ℝ) * Real.log (1 + HeavyRows.moment f r) - θ / 5 * (q : ℝ)^2 * s := by
  let X := fun x => Z x i₀ i₀
  let r := RectangleEntropy.momentOrder q theta
  let s := mean S p (fun x => -Real.log (f (X x)))
  let L := Real.log (1 + HeavyRows.moment f r)
  have hs : 0 ≤ s := h.mean_nonneg fun x _ =>
    neg_nonneg.mpr (Real.log_nonpos (nf.nonneg _) (nf.le_one _))
  have hL : 0 ≤ L := Real.log_nonneg (le_add_of_nonneg_right (HeavyRows.moment_nonneg nf r))
  have ref : obs S p X ≤ (r : ℝ) * s + L := reference_entropy h X nf hf (reference_order_pos hq)
  have grid := matrix_grid i₀ Z h inj rect perm hg
  have hu := RectangleEntropy.moment_estimate grid (by omega) (h.obs_nonneg X) hs hL
    theta_pos.le theta_le_one le_rfl ref
  rw [matrix_entropy h Z inj] at hu
  exact hu

end Unity.EntropyGain
