module

public import UnityRelations.MomentInductionGridLimit
public import UnityRelations.MomentInductionGridEntropy
public import UnityRelations.EntropyGainMatrix

@[expose] public section

/-! The entropy estimate for all sparse classes, with the finite
matrix bound applied after closing each truncation under permutations. -/
noncomputable section
namespace Unity.MomentInduction
open Unity.HeavyRows Unity.EntropyGain Unity.RectangleEntropy MatrixSum

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {d q : ℕ}
  {f : G → ℝ} {V : ℝ}

theorem matrix_law_estimate (hq : 2 ≤ q) (nf : Normal f) (hf : ∀ x, 0 < f x)
    (hg : ForAllLaws (fun x => -Real.log (f x)) q) :
    LawEstimate f q theta := by
  intro i₀ S p hl hr hperm
  exact matrix_bound hq i₀ S p id hl Function.injective_id.injOn hr hperm nf hf hg

/-- For each available pointwise estimate, the same bound holds on
every finite truncation and hence on the full sum. -/
theorem grid_bound (hd : 2 ≤ d + 1) (nf : Normal f) (hf : ∀ x, 0 < f x)
    (hg : ForAllLaws (fun x => -Real.log (f x)) (d+1))
    {L : ℝ} (hL : 0 ≤ L) (hV : ∀ x, x ≠ 0 → f x ≤ Real.exp (-L)) :
    grid f d ≤ Real.exp
      (2 * ((d+1 : ℕ) : ℝ) * Real.log (1 + moment f (momentOrder (d+1) theta)) -
        theta/5 * ((d+1 : ℕ) : ℝ)^2 * (L/4)) :=
  ((matrix_law_estimate hd nf hf hg).finite theta_pos.le 0 hf L).grid_le nf hf hL hV

/-- A single allowance s works for every admissible L. Taking the
slack in the logarithmic estimate avoids interchanging an optimizing
choice of cost with the limit over finite sets. -/
theorem grid_entropy (hd : 2 ≤ d + 1) (nf : Normal f) (hf : ∀ x, 0 < f x)
    (hg : ForAllLaws (fun x => -Real.log (f x)) (d+1))
    (hv : ∀ x, x ≠ 0 → f x ≤ V) (hz : 0 < grid f d) :
    ∃ s : ℝ, (∀ L : ℝ, 0 ≤ L → V ≤ Real.exp (-L) → L/4 ≤ s) ∧
      Real.log (grid f d) ≤
        2 * ((d+1 : ℕ) : ℝ) * Real.log (1 + moment f (momentOrder (d+1) theta)) -
          theta/5 * ((d+1 : ℕ) : ℝ)^2 * s := by
  let C := 2 * ((d+1 : ℕ) : ℝ) * Real.log (1 + moment f (momentOrder (d+1) theta))
  let D := theta/5 * ((d+1 : ℕ) : ℝ)^2
  have hD : 0 < D := mul_pos (div_pos theta_pos (by norm_num)) (by positivity)
  refine ⟨(C - Real.log (grid f d))/D,?_,?_⟩
  · intro L hL hV
    have hu : Real.log (grid f d) ≤ C - D * (L/4) :=
      (Real.log_le_iff_le_exp hz).mpr
        (grid_bound hd nf hf hg hL (fun x hx => (hv x hx).trans hV))
    exact (le_div_iff₀ hD).mpr (by linarith only [hu])
  · change Real.log (grid f d) ≤ C - D * ((C - Real.log (grid f d))/D)
    rw [mul_div_cancel₀ _ hD.ne',sub_sub_cancel]

end Unity.MomentInduction
end
