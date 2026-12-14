module

public import UnityRelations.ColourLower
public import UnityRelations.FiniteColour
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Compactness and bounded-height bookkeeping at the upper-bound end.
These are implications from actual finite colourings, not numerical
assumptions about their existence. -/

namespace Unity.ColourGlue

open Finset Real Filter Colouring13
open scoped Topology Classical BigOperators
noncomputable section

private def localGood (H : ℕ) {q : ℕ} (S : Finset Root) (c : Root → Fin q) : Prop :=
  ∀ t, Independent H {z | z ∈ S ∧ c z = t}

private theorem localGood_congr {H q : ℕ} {S : Finset Root} {c d : Root → Fin q}
    (hc : localGood H S c) (h : ∀ z ∈ S, c z = d z) : localGood H S d := by
  intro t
  apply (hc t).monotone_set
  intro z hz
  exact ⟨hz.1, (h z hz.1).trans hz.2⟩

/-- A uniform number of colours on all finite supports gives that
number on the whole (infinite) set of complex roots of unity. -/
theorem palette_of_finite (H q : ℕ)
    (hfinite : ∀ S : Finset Root, ∃ c : Root → Fin q,
      ∀ t, Independent H {z | z ∈ S ∧ c z = t}) :
    Palette H q := by
  let K := fun S : Finset Root => {c : Root → Fin q | localGood H S c}
  have hsub {S T : Finset Root} (h : S ⊆ T) : K T ⊆ K S := by
    intro c hc
    change localGood H T c at hc
    intro t
    exact (hc t).monotone_set fun z hz => ⟨h hz.1, hz.2⟩
  have hdir : Directed (· ⊇ ·) K := by
    intro S T
    exact ⟨S ∪ T, hsub subset_union_left, hsub subset_union_right⟩
  have hne (S : Finset Root) : (K S).Nonempty := hfinite S
  have hcl (S : Finset Root) : IsClosed (K S) := by
    let proj : (Root → Fin q) → (S → Fin q) := fun c x => c x.1
    have hcont : Continuous proj := continuous_pi fun x => continuous_apply x.1
    have heq : K S = proj ⁻¹' (proj '' K S) := by
      ext c
      constructor
      · exact fun hc => ⟨c, hc, rfl⟩
      · rintro ⟨f, hf, hfc⟩
        exact localGood_congr hf (fun x hx => congrFun hfc ⟨x, hx⟩)
    rw [heq]
    exact (isClosed_discrete _).preimage hcont
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hne (fun S => (hcl S).isCompact) hcl
  refine ⟨c, fun t S hs a ha hz x hx => ?_⟩
  have hcol : localGood H S c := Set.mem_iInter.mp hc S
  exact hcol t S (fun z hz => ⟨hz, hs hz⟩) a ha hz x hx

theorem common_order (S : Finset Root) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ S, (z : ℂ) ^ m = 1 := by
  let ord (z : Root) := Classical.choose z.property
  have ho (z : Root) := Classical.choose_spec z.property
  refine ⟨∏ z ∈ S, ord z, prod_pos (fun z _ => (ho z).1), ?_⟩
  intro z hz
  obtain ⟨k, hk⟩ := dvd_prod_of_mem ord hz
  rw [hk, pow_mul, (ho z).2, one_pow]

/-- It is enough to construct finite colourings of every cyclic group
with a common palette bound. -/
theorem palette_of_cyclic (H q : ℕ)
    (hcyclic : ∀ m : ℕ, 0 < m → ∃ c : Root → Fin q,
      ∀ t, Independent H {z | (z : ℂ)^m = 1 ∧ c z = t}) :
    Palette H q := by
  apply palette_of_finite
  intro S
  obtain ⟨m, hm, hs⟩ := common_order S
  obtain ⟨c, hc⟩ := hcyclic m hm
  exact ⟨c, fun t => (hc t).monotone_set fun z hz => ⟨hs z hz.1, hz.2⟩⟩

private theorem palette_mono {H K q : ℕ} (h : H ≤ K) (hp : Palette K q) : Palette H q :=
  ⟨hp.choose, fun t => (hp.choose_spec t).mono_height h⟩

private theorem chromatic_le {H q : ℕ} (h : Palette H q) : chromatic H ≤ q :=
  Nat.sInf_le (show q ∈ {q' : ℕ | Palette H q'} from h)

/-- Turning the quantitative construction for sufficiently large H into
the full paper statement. All analytic, fractional and small-H bookkeeping
is discharged; a genuinely uniform all-order palette is still required. -/
theorem target_of_eventual_palettes {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ᶠ H : ℕ in atTop, ∃ q : ℕ, Palette H q ∧
      (q : ℝ) ≤ 2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1) +
        C * log (log (3 * (H : ℝ)))) :
    Target := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hU
  let H₀ := max N 1
  obtain ⟨q₀, hp₀, _⟩ := hN H₀ (le_max_left _ _)
  have hlog3 : 0 < log (log (3 : ℝ)) := by
    apply log_pos
    rw [← exp_lt_exp, exp_log (by norm_num : (0 : ℝ) < 3)]
    exact exp_one_lt_three
  let C' := max C ((q₀ : ℝ) / log (log 3))
  refine ⟨C', hC.trans (le_max_left _ _), fun H hH => ?_⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hp : 0 < 3 * (H : ℝ) := by linarith
  have hle : log (3 : ℝ) ≤ log (3 * (H : ℝ)) := log_le_log (by norm_num) (by linarith)
  have hlog3' : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have hd : log (log (3 : ℝ)) ≤ log (log (3 * (H : ℝ))) := log_le_log hlog3' hle
  have hd₀ := hlog3.le.trans hd
  suffices h :
      ∃ q : ℕ, Palette H q ∧
        (q : ℝ) ≤ 2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1) +
          C' * log (log (3 * (H : ℝ))) by
    obtain ⟨q, hq, hbound⟩ := h
    have hfinite : ∃ q, Palette H q := ⟨q, hq⟩
    refine ⟨hfinite, ColourLower.sharp_fractional_lower H
      ⟨q, fun x hx => ratio_le_palette hq hx⟩, fractional_le_chromatic hfinite, ?_⟩
    exact (show (chromatic H : ℝ) ≤ q by exact_mod_cast chromatic_le hq).trans hbound
  by_cases hlarge : N ≤ H
  · obtain ⟨q, hq, hq'⟩ := hN H hlarge
    refine ⟨q, hq, hq'.trans ?_⟩
    gcongr
    exact le_max_left _ _
  · refine ⟨q₀, palette_mono (by omega : H ≤ H₀) hp₀, ?_⟩
    have hC₀ : (0 : ℝ) ≤ C' := hC.trans (le_max_left _ _)
    have hC₁ : (q₀ : ℝ) ≤ C' * log (log 3) :=
      (div_le_iff₀ hlog3).mp (le_max_right _ _)
    have hC₂ := hC₁.trans (mul_le_mul_of_nonneg_left hd hC₀)
    have hmain : 0 ≤ 2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1) := by
      apply mul_nonneg (by positivity)
      exact log_nonneg (by linarith)
    linarith

end
end Unity.ColourGlue
