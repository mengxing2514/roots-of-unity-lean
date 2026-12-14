module

public import UnityRelations.EntropyGainCopy
public import UnityRelations.EntropyGainFamily

/-! Exact conditional sampling identities for one rectangle. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical Pointwise

namespace Unity.EntropyGain

variable {Ω α β γ : Type*} {S : Finset Ω} {p : Ω → ℝ}

theorem copy_obs (h : Law S p) (Y : Ω → β) (X : Ω → α) :
    obs (copied S Y) (coupled S p Y) (fun a => X a.1) = obs S p X :=
  obs_transport fun f => copy_first h Y (fun x => f (X x))

theorem copy_joint_obs (h : Law S p) (Y : Ω → β) (X : Ω → α) (V : β → γ) :
    obs (copied S Y) (coupled S p Y)
      (joint (fun a => X a.2) (fun a => V (Y a.1))) = obs S p (joint X (fun x => V (Y x))) := by
  apply obs_transport
  intro f
  refine Eq.trans ?_ (copy_second h Y (fun x => f (X x, V (Y x))))
  refine sum_congr rfl fun a ha => ?_
  simp only [joint, (mem_copied.mp ha).2]

theorem copy_independent (h : Law S p) (X : Ω → α) (Y : Ω → β) :
    obs (copied S Y) (coupled S p Y)
      (joint (joint (fun a => X a.1) (fun a => X a.2)) (fun a => Y a.1)) -
      obs (copied S Y) (coupled S p Y) (fun a => Y a.1) =
      2 * (obs S p (joint X Y) - obs S p Y) := by
  refine (copy_formula h X Y (id : α × α → α × α)).trans ?_
  rw [obs_chain h, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  let T := fibre S Y b
  let q := given S p Y b
  let A := support T X
  let w := pushed T q X
  have hw : Law A w := (h.condition hb).pushed X
  change pushed S p Y b * obs (A ×ˢ A) (fun a => w a.1 * w a.2) id =
    2 * (pushed S p Y b * entropy A w)
  rw [obs_injective (X := id) (fun _ _ _ _ e => e), entropy_pair hw]
  ring

variable {G : Type*} [AddCommGroup G]

/-- Independent conditional samples of A share B and C. Their corresponding
fourth corners are supplied by the two full draws. -/
def rectangleVars (A B C D : Ω → G) : RectangleEntropy.Variables (Ω × Ω → G) where
  a := {fun x => A x.1}
  a' := {fun x => A x.2}
  b := {fun x => B x.1}
  c := {fun x => C x.1}
  d := {fun x => D x.1}
  d' := {fun x => D x.2}
  u := {fun x => A x.1 - B x.1}
  u' := {fun x => A x.2 - B x.1}
  w := {fun x => A x.1 - A x.2}

theorem sampled_law (h : Law S p) (A B C D : Ω → G) (m : ℝ)
    (ha : obs S p A = m) (hb : obs S p B = m) (hc : obs S p C = m) (hd : obs S p D = m)
    (rect : ∀ x ∈ S, A x - B x = C x - D x) :
    RectangleEntropy.Law (family G (copy_law h (joint B C))) (rectangleVars A B C D) m := by
  let Y := joint B C
  let T := copied S Y
  let w := coupled S p Y
  have hs : Law T w := copy_law h Y
  have snd (x) (hx : x ∈ T) : B x.2 = B x.1 ∧ C x.2 = C x.1 :=
    Prod.mk.inj ((mem_copied.mp hx).2 : (B x.2,C x.2) = (B x.1,C x.1))
  have eq₁ (x) (hx : x ∈ T) : A x.1 - B x.1 = C x.1 - D x.1 :=
    rect x.1 (mem_copied.mp hx).1.1
  have eq₂ (x) (hx : x ∈ T) : A x.2 - B x.1 = C x.1 - D x.2 := by
    simpa only [(snd x hx).1, (snd x hx).2] using rect x.2 (mem_copied.mp hx).1.2
  constructor
  · exact (family_one hs _).trans ((copy_obs h Y A).trans ha)
  · exact (family_one hs _).trans ((copy_obs h Y B).trans hb)
  · exact (family_one hs _).trans ((copy_obs h Y C).trans hc)
  · exact (family_one hs _).trans ((copy_obs h Y D).trans hd)
  · apply family_knows
    intro x hx y hy
    simp only [rectangleVars, readout_union, readout_singleton]
    rintro ⟨e₁,e₂,e₃⟩
    have dx : D x.1 = C x.1 - (A x.1 - B x.1) := by rw [eq₁ x hx, sub_sub_cancel]
    rw [dx, e₁, e₂, e₃, eq₁ y hy, sub_sub_cancel]
  · apply family_knows
    intro x hx y hy
    simp only [rectangleVars, readout_union, readout_singleton]
    rintro ⟨e₁,e₂⟩
    rw [eq₁ x hx, eq₁ y hy, e₁, e₂]
  · apply family_knows
    intro x hx y hy
    simp only [rectangleVars, readout_union, readout_singleton]
    rintro ⟨e₁,e₂⟩
    rw [eq₂ x hx, eq₂ y hy, e₁, e₂]
  · apply family_knows
    intro x _ y _
    simp only [rectangleVars, readout_union, readout_singleton]
    rintro ⟨e₁,e₂⟩
    rw [e₁] at e₂
    exact sub_right_inj.mp e₂
  · apply family_knows
    intro x _ y _
    simp only [rectangleVars, readout_union, readout_singleton]
    rintro ⟨e₁,e₂⟩
    rw [e₁, e₂]
  · apply family_knows
    intro x _ y _
    simp only [rectangleVars, readout_union, readout_singleton]
    rintro ⟨e₁,e₂⟩
    simpa using congrArg₂ (fun u v : G => u-v) e₁ e₂
  · simp only [rectangleVars, family_two]
    exact (copy_joint_obs h Y A Prod.snd).trans (copy_obs h Y (joint A C)).symm
  · simp only [rectangleVars, family_three]
    exact (copy_joint_obs h Y A id).trans (copy_obs h Y (joint A Y)).symm
  · simp only [rectangleVars, family_two]
    exact (copy_joint_obs h Y D Prod.snd).trans (copy_obs h Y (joint D C)).symm
  · simp only [rectangleVars, family_three, family_two, family_four]
    have h₁ : obs T w (fun a => Y a.1) = obs S p Y := copy_obs h Y Y
    have h₂ : obs T w (joint (fun a => A a.1) (fun a => Y a.1)) =
        obs S p (joint A Y) := copy_obs h Y (joint A Y)
    have h₃ : obs T w (joint (fun a => A a.2) (fun a => Y a.1)) =
        obs S p (joint A Y) := copy_joint_obs h Y A id
    change obs T w (joint (joint (fun a => A a.1) (fun a => A a.2)) (fun a => Y a.1)) +
        obs T w (fun a => Y a.1) =
      obs T w (joint (fun a => A a.1) (fun a => Y a.1)) +
        obs T w (joint (fun a => A a.2) (fun a => Y a.1))
    have hh : obs T w (joint (joint (fun a => A a.1) (fun a => A a.2)) (fun a => Y a.1)) -
        obs T w (fun a => Y a.1) = 2 * (obs S p (joint A Y) - obs S p Y) :=
      copy_independent h A Y
    linarith only [h₁, h₂, h₃, hh]

end Unity.EntropyGain
