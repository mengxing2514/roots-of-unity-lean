module

public import UnityRelations.RoughTruncate
public import UnityRelations.RoughTerminal
public import UnityRelations.RoughChain
public import UnityRelations.UpperPalette

@[expose] public section

/-! Assemble the complete rooted exponential bound from one compression
stage. The interface is on the actual finite prime cube and the actual
integer arrays, and has no stage-to-stage encoding choices. -/
namespace Unity.RoughClosing
open Finset Real Filter
open CyclotomicBox BoundaryTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

def Admissible (R : Finset ℕ) (j K : ℕ) (x : ℝ)
    (F : Finset (Digits (n R) → ℤ)) : Prop :=
  (∀ c ∈ F, RoughTruncate.Rooted R j K c) ∧
    ∃ C : Finset (Digits (n R)), (C.card : ℝ) ≤ j * exp (exp x) ∧
      ∀ c ∈ F, ∀ t, c t ≠ 0 → t ∈ C

/-- The sole application-specific remaining theorem is to produce the
successor records with this cost for one compression stage. -/
def Stages (A : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop,
    ∀ (R : Finset ℕ) (j K : ℕ),
    (∀ p ∈ R, p.Prime ∧ PrimeDivisor.cutoff H < p ∧ p ≤ j) →
    PrimeDivisor.cutoff H ≤ j →
    (K:ℝ) ≤ (H:ℝ)*(log (H:ℝ))^3 →
    ∀ x, 16*log (log (PrimeDivisor.cutoff H : ℝ)) ≤ x →
      RoughChain.HalfStep (Admissible R j K) x ((2/3:ℝ)*x)
        (RoughChain.perStage j A K (log (PrimeDivisor.cutoff H : ℝ)) x)

private theorem step_mono {X : Type*} {ok : ℝ → Finset X → Prop} {x y c d : ℝ}
    (h : RoughChain.HalfStep ok x y c) (hcd : c ≤ d) :
    RoughChain.HalfStep ok x y d := by
  intro F hF
  obtain ⟨q,g,hf,hg,hq⟩ := h F hF
  exact ⟨q,g,hf,hg,hq.trans (exp_le_exp.mpr hcd)⟩

theorem theorem13_of_stages {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (hStage : Stages A₀) :
    Colouring13.Target := by
  obtain ⟨A₁,hA₁,hTerminal⟩ := RoughTerminal.terminal_count
  let A := max A₀ A₁
  have hA : 1 ≤ A := hA₀.trans (le_max_left _ _)
  let b := log (2:ℝ)
  have hb : 0 ≤ b := log_nonneg (by norm_num)
  let D := RoughChain.finalConstant A b
  have hD : 0 ≤ D := by unfold D RoughChain.finalConstant; positivity
  apply UpperPalette.target_of_rooted_exponential hD
  have hlog : Tendsto (fun H : ℕ => log (H:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hStage,hlog.eventually_ge_atTop 3,eventually_ge_atTop 2]
    with H hStage hlog hH
  intro R K hrough hK j F hF
  let Y := PrimeDivisor.cutoff H
  have hH' : (2:ℝ) ≤ H := by exact_mod_cast hH
  have hk := RoughBudget.rough_cutoff_floor_bounds hH' (show 1 ≤ log (H:ℝ) by linarith)
  change (H:ℝ)^2*(log (H:ℝ))^50/2 ≤ (Y:ℝ) ∧ (Y:ℝ) ≤ (H:ℝ)^2*(log (H:ℝ))^50 at hk
  have hHY : (H:ℝ) ≤ Y := by
    refine le_trans ?_ hk.1
    have h₁ : (1:ℝ) ≤ (log (H:ℝ))^50 := one_le_pow₀ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (H:ℝ)), hH',
      mul_nonneg (show (0:ℝ) ≤ H by positivity) (show (0:ℝ) ≤ H-2 by linarith)]
  have hY : 2 ≤ Y := by exact_mod_cast hH'.trans hHY
  have hlogY : 3 ≤ log (Y:ℝ) :=
    hlog.trans (log_le_log (by positivity : (0:ℝ) < H) hHY)
  apply RoughTruncate.bound_of_small_axes (R := R) hrough ?_ F hF
  intro T hT G hG
  classical
  by_cases hg : G.Nonempty
  · obtain ⟨c,hc⟩ := hg
    have hJ : Y < j := by
      have h := RoughTerminal.rooted_size_gt (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩)
        (hG c hc).1 (hG c hc).2.1
      rwa [(hG c hc).2.2.1] at h
    have hj : 0 < j := by omega
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj
    let x₀ := log (2*(j:ℝ))
    have hx₀ : 0 ≤ x₀ := by
      have hh : (1:ℝ) ≤ j := by exact_mod_cast hj
      exact log_nonneg (by linarith)
    have hxmax : x₀ ≤ b + log (j:ℝ) := by
      rw [show x₀ = log (2*(j:ℝ)) from rfl,log_mul (by norm_num) hj0.ne']
    have hin : Admissible T j K x₀ G :=
      ⟨hG,univ,RoughTruncate.initial_envelope hj (fun p hp => ⟨(hT p hp).1,(hT p hp).2.2⟩),
        fun _ _ _ _ => mem_univ _⟩
    apply RoughChain.exponential hH' hlog (by positivity : (0:ℝ) ≤ K) hK hk.1 hk.2
      (by exact_mod_cast hJ.le) hA hb hx₀ hxmax ?_ ?_ G hin
    · intro x hx
      apply step_mono (hStage T j K hT hJ.le hK x hx)
      unfold RoughChain.perStage
      have hlogY0 : 0 ≤ log (Y:ℝ) := by linarith
      have hLogLog : 0 < log (log (Y:ℝ)) := log_pos (by linarith)
      have hx0 : 0 ≤ x := by linarith
      have h2j : 0 ≤ log (2*(j:ℝ)) := hx₀
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show A₀ ≤ A from le_max_left _ _) (by positivity))
      exact add_nonneg (add_nonneg (RoughBudget.term_nonneg hlogY0 hx0) (by positivity)) (by positivity)
    · intro x hx G' hG'
      obtain ⟨hg',C,hC,hcover⟩ := hG'
      have hs := RoughTerminal.small_envelope (by linarith : 0 < log (Y:ℝ)) hx.le hC
      have ht := hTerminal Y hY (by linarith) T (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩)
        C j K (by positivity) hs G' (fun v hv => ⟨(hg' v hv).1.1,(hg' v hv).2.2.1,
          hcover v hv,fun i => by exact_mod_cast (hg' v hv).2.2.2 i⟩)
      refine ht.trans (exp_le_exp.mpr ?_)
      unfold RoughChain.terminal
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show A₁ ≤ A from le_max_right _ _) (by positivity)) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hg,card_empty,Nat.cast_zero]
    exact (exp_pos _).le

end
end Unity.RoughClosing
