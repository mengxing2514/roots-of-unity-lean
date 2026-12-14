module

public import UnityRelations.CorrelationSaturation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A dimension bound from symmetries and supermodularity

A small positive multiple of the squared rank makes the objective
strictly supermodular along pairs of distinct saturated translates.
An approximate maximizer is therefore invariant. The argument works
for any family of symmetries, without a compactness assumption.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Module Submodule
open scoped Classical
variable {G κ : Type*} [AddCommGroup G] [Module.Finite ℤ G]

private theorem sq_rank_gap (n k l : ℕ) (hr : k + l = n + n) (hk : n < k) :
    2 * (n : ℝ)^2 + 2 ≤ (k : ℝ)^2 + (l : ℝ)^2 := by
  have hkn : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have h : (k : ℝ) + (l : ℝ) = n + n := by exact_mod_cast hr
  have he : (l : ℝ) = n + n - k := by linarith
  rw [he]
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - n - 1 by linarith)
    (show 0 ≤ (k : ℝ) - n + 1 by linarith)]

private theorem near_max {X : Type*} [Nonempty X] (s : X → ℝ) (hb : BddAbove (Set.range s))
    {c : ℝ} (hc : 0 < c) : ∃ x, ∀ y, s y < s x + c := by
  obtain ⟨r,⟨x,rfl⟩,h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty s)
    (sub_lt_self (sSup (Set.range s)) hc)
  refine ⟨x,fun y => lt_of_le_of_lt (le_csSup hb (Set.mem_range_self y)) ?_⟩
  linarith

/-- To bound a supermodular quantity it suffices to check its invariant
submodules. Saturating a submodule can only increase the quantity. -/
theorem invariant_bound (σ : κ → G ≃ₗ[ℤ] G) (D : Submodule ℤ G → ℝ)
    (hb : ∃ L : ℝ, ∀ V, D V ≤ L)
    (hsat : ∀ V, D V ≤ D (saturation V))
    (hsym : ∀ i V, D (V.map (σ i).toLinearMap) = D V)
    (hsuper : ∀ V W, saturation V = V → saturation W = W →
      D V + D W ≤ D (V ⊔ W) + D (V ⊓ W))
    (hinv : ∀ V, (∀ i, V.map (σ i).toLinearMap = V) → D V ≤ 0)
    (V₀ : Submodule ℤ G) : D V₀ ≤ 0 := by
  by_contra! hpos
  let N : ℝ := finrank ℤ G
  let c := D V₀ / (N^2+1)
  have hc : 0 < c := div_pos hpos (by positivity)
  have hc' : c * (N^2+1) = D V₀ := div_mul_cancel₀ _ (by positivity)
  let score := fun V : Submodule ℤ G => D V + c * (finrank ℤ V : ℝ)^2
  have hcap (V : Submodule ℤ G) : c * (finrank ℤ V : ℝ)^2 ≤ c * N^2 := by
    have hv : (finrank ℤ V : ℝ) ≤ N := by unfold N; exact_mod_cast V.finrank_le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2) hc.le
  obtain ⟨L,hL⟩ := hb
  have hbounded : BddAbove (Set.range score) := by
    refine ⟨L + c * N^2, ?_⟩
    rintro _ ⟨V,rfl⟩
    exact add_le_add (hL V) (hcap V)
  obtain ⟨U,hU⟩ := near_max score hbounded hc
  let V := saturation U
  have hV : saturation V = V := saturation_idem U
  have hn (W) : score W < score V + c := by
    apply lt_of_lt_of_le (hU W)
    apply add_le_add_left
    unfold score V
    rw [finrank_saturation]
    exact add_le_add_left (hsat U) _
  have hfix : ∀ i, V.map (σ i).toLinearMap = V := by
    intro i
    by_contra hne
    let W := V.map (σ i).toLinearMap
    have hW : saturation W = W := by unfold W; rw [saturation_map, hV]
    have hd := hsuper V W hV hW
    have hw : D W = D V := hsym i V
    rw [hw] at hd
    have hr := finrank_sup_inf V W
    have he : finrank ℤ W = finrank ℤ V := finrank_map_symmetry V (σ i)
    rw [he] at hr
    have hg := mul_le_mul_of_nonneg_left (sq_rank_gap _ _ _ hr
      (finrank_lt_sup_map hV (σ i) hne)) hc.le
    have h₁ := hn (V ⊔ W)
    have h₂ := hn (V ⊓ W)
    unfold score at h₁ h₂
    linarith only [hd,hg,h₁,h₂]
  have h₁ := hn V₀
  unfold score at h₁
  linarith only [h₁, hinv V hfix, hcap V, hc',
    mul_nonneg hc.le (sq_nonneg (finrank ℤ V₀ : ℝ))]

end Unity.Correlation
end
