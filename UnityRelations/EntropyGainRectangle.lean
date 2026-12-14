module

public import UnityRelations.EntropyGainReplica
public import UnityRelations.EntropyGain

/-! Inequality (8) for a genuine finite probability law. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical Pointwise

namespace Unity.EntropyGain

variable {Ω G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset Ω} {p : Ω → ℝ}
    {ℓ : G → ℝ} {q : ℕ}

def theta : ℝ := gainConstant / (3 + gainConstant)

theorem theta_pos : 0 < theta :=
  div_pos gainConstant_pos (by linarith [gainConstant_pos])

theorem theta_le_one : theta ≤ 1 := by
  rw [theta, div_le_iff₀ (by linarith [gainConstant_pos] : 0 < 3 + gainConstant)]
  linarith

/-- All positive-probability fibres of (B,C) are used. Their actual
conditional weights give the laws on which the gain is evaluated. -/
theorem sampled_gain (h : Law S p) (A B C D : Ω → G) (hg : ForAllLaws ℓ q) :
    RectangleEntropy.Gain (family G (copy_law h (joint B C))) (rectangleVars A B C D)
      gainConstant ((q : ℝ) * mean S p (fun x => ℓ (A x)) / 100) := by
  let Y := joint B C
  let T := copied S Y
  let w := coupled S p Y
  let V b := support (fibre S Y b) A
  let u b := pushed (fibre S Y b) (given S p Y b) A
  refine hg.rectangle (support S Y) (pushed S p Y) V u
    (fun i hi => ((h.pushed Y).pos i hi).le) (fun i hi => (h.condition hi).pushed A) ?_ ?_ ?_
  · simp only [RectangleEntropy.Entropy.cond, rectangleVars, family_two, family_three]
    have h₁ : obs T w (joint (fun a => A a.1) (fun a => Y a.1)) =
        obs S p (joint A Y) := copy_obs h Y (joint A Y)
    have h₂ : obs T w (fun a => Y a.1) = obs S p Y := copy_obs h Y Y
    exact (congrArg₂ (fun x y : ℝ => x-y) h₁ h₂).trans (obs_chain h A Y)
  · simp only [RectangleEntropy.Entropy.cond, rectangleVars, family_two, family_three]
    refine (copy_formula h A Y (fun a => a.1 - a.2)).trans ?_
    exact sum_congr rfl fun b _ =>
      congrArg (fun z => pushed S p Y b * z) (obs_difference (V b) (u b))
  · refine (mean_fibres h Y (fun x => ℓ (A x))).symm.trans ?_
    exact sum_congr rfl fun b _ =>
      congrArg (fun z => pushed S p Y b * z) (mean_push _ _ A ℓ).symm

/-- Entropy of three observed corners, which determine the fourth. -/
theorem rectangle_bound (h : Law S p) (A B C D : Ω → G) (m : ℝ)
    (ha : obs S p A = m) (hb : obs S p B = m) (hc : obs S p C = m) (hd : obs S p D = m)
    (rect : ∀ x ∈ S, A x - B x = C x - D x) (hg : ForAllLaws ℓ q) :
    obs S p (joint A (joint B C)) ≤
      3*m - theta * (m - (q : ℝ) * mean S p (fun x => ℓ (A x)) / 100) := by
  have law := sampled_law h A B C D m ha hb hc hd rect
  have bound := RectangleEntropy.eight_stronger law gainConstant_pos.le (sampled_gain h A B C D hg)
  rw [RectangleEntropy.deficit_eq law] at bound
  simp only [rectangleVars, family_three] at bound
  let Y := joint B C
  have hcopy : obs (copied S Y) (coupled S p Y)
      (joint (fun x => A x.1) (joint (fun x => B x.1) (fun x => C x.1))) =
      obs S p (joint A (joint B C)) := copy_obs h Y (joint A Y)
  unfold Y at hcopy
  rw [hcopy] at bound
  unfold theta
  linarith only [bound]

end Unity.EntropyGain
