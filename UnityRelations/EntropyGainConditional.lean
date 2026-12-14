module

public import UnityRelations.EntropyGainObservation
public import Mathlib.Tactic.Tauto

/-! The finite chain rule, conditioning, and entropy submodularity. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace Unity.EntropyGain

variable {Ω α β γ : Type*} {S : Finset Ω} {p : Ω → ℝ}

theorem pushed_given (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    pushed (fibre S Y b) (given S p Y b) X a =
      pushed S p (joint X Y) (a,b) / pushed S p Y b := by
  have hf : fibre (fibre S Y b) X a = fibre S (joint X Y) (a,b) := by
    ext x
    simp only [mem_fibre, joint, Prod.mk.injEq]
    tauto
  unfold pushed
  rw [hf, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun x _ => div_eq_mul_inv _ _

def conditionalInformation (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (x : Ω) : ℝ :=
  -Real.log (pushed (fibre S Y (Y x)) (given S p Y (Y x)) X (X x))

theorem conditional_as_mean (h : Law S p) (X : Ω → α) (Y : Ω → β) :
    obs S p (joint X Y) - obs S p Y = mean S p (conditionalInformation S p X Y) := by
  rw [obs_eq, obs_eq, mean, mean, mean, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hj := (h.pushed (joint X Y)).pos _ (support_mem _ hx)
  have hy := (h.pushed Y).pos _ (support_mem _ hx)
  rw [conditionalInformation, pushed_given, ← show joint X Y x = (X x, Y x) from rfl,
    Real.log_div hj.ne' hy.ne']
  ring

theorem obs_chain (h : Law S p) (X : Ω → α) (Y : Ω → β) :
    obs S p (joint X Y) - obs S p Y =
      ∑ y ∈ support S Y, pushed S p Y y * obs (fibre S Y y) (given S p Y y) X := by
  rw [conditional_as_mean h, ← mean_fibres h Y]
  refine sum_congr rfl fun y _ => ?_
  rw [obs_eq]
  apply congrArg (fun z => pushed S p Y y * z)
  refine sum_congr rfl fun x hx => ?_
  rw [conditionalInformation, (mem_fibre.mp hx).2]

/-- A coarser conditioning observation gives at least as much expected entropy. -/
theorem conditioning_le (h : Law S p) (X : Ω → α) {Y : Ω → β} {Z : Ω → γ}
    (coarser : ∀ x ∈ S, ∀ y ∈ S, Y x = Y y → Z x = Z y) :
    obs S p (joint X Y) - obs S p Y ≤ obs S p (joint X Z) - obs S p Z := by
  rw [obs_chain h, conditional_as_mean h X Z, ← mean_fibres h Y]
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ ((h.pushed Y).pos _ hb).le
  obtain ⟨x, hx, rfl⟩ := mem_support.mp hb
  have hz {u : Ω} (hu : u ∈ fibre S Y (Y x)) : Z u = Z x :=
    coarser u (mem_fibre.mp hu).1 x hx (mem_fibre.mp hu).2
  have subset : support (fibre S Y (Y x)) X ⊆ support (fibre S Z (Z x)) X := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_support.mp ha
    exact support_mem X (mem_fibre.mpr ⟨(mem_fibre.mp hu).1, hz hu⟩)
  have hy := (h.condition (support_mem Y hx)).pushed X
  have hz' := (h.condition (support_mem Z hx)).pushed X
  refine (hy.cross_entropy _ (fun a ha => hz'.pos a (subset ha)) (hz'.mass_le subset)).trans_eq ?_
  rw [mean_push]
  refine sum_congr rfl fun u hu => ?_
  rw [conditionalInformation, hz hu]

theorem obs_common (h : Law S p) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hx : ∀ x ∈ S, ∀ y ∈ S, X x = X y → Z x = Z y)
    (hy : ∀ x ∈ S, ∀ y ∈ S, Y x = Y y → Z x = Z y) :
    obs S p (joint X Y) + obs S p Z ≤ obs S p X + obs S p Y := by
  have he : obs S p (joint X Z) = obs S p X := by
    apply obs_equiv h
    intro x hx' y hy'
    exact ⟨fun he => congrArg Prod.fst he, fun he => Prod.ext he (hx x hx' y hy' he)⟩
  linarith only [conditioning_le h X hy, he]

end Unity.EntropyGain
