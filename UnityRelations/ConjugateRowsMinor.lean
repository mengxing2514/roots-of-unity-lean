module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Selecting an invertible minor by extending rational coordinate maps. -/

@[expose] public section
noncomputable section

namespace Unity.ConjugateRows
open Submodule Module Finset

variable {J ι : Type} [Fintype J] [Fintype ι] [DecidableEq ι]

private theorem interpolate {K : Type} [Field K] [Algebra ℚ K] {x : ι → K}
    (hx : LinearIndependent ℚ x) (y : ι → K) :
    ∃ f : K →ₗ[ℚ] K, ∀ i, f (x i) = y i := by
  let u := Fintype.linearCombination ℚ x
  obtain ⟨g, hg⟩ := u.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hx.fintypeLinearCombination_injective)
  refine ⟨(Fintype.linearCombination ℚ y).comp g, fun i => ?_⟩
  have hi : g (x i) = Pi.single i 1 := by
    simpa only [u, LinearMap.comp_apply, LinearMap.id_apply,
      Fintype.linearCombination_apply_single, one_smul] using LinearMap.congr_fun hg (Pi.single i 1)
  rw [LinearMap.comp_apply, hi, Fintype.linearCombination_apply_single, one_smul]

/-- Distinct embeddings as numerous as the degree span all rational linear
maps. Restricting to independent columns preserves surjectivity of evaluation. -/
theorem minor {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    {f : J → (K →ₐ[ℚ] K)} (hf : Function.Injective f)
    (hc : Fintype.card J = finrank ℚ K)
    {x : ι → K} (hx : LinearIndependent ℚ x) :
    ∃ e : ι ↪ J, (Matrix.of fun i j => f (e i) (x j)).det ≠ 0 := by
  classical
  let g := fun j => (f j).toLinearMap
  have hg : LinearIndependent K g := (linearIndependent_algHom_toLinearMap ℚ K K).comp f hf
  have htop : span K (Set.range g) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, finrank_linearMap_self, finrank_span_eq_card hg, hc]
  let v := fun j i => f j (x i)
  have hs : span K (Set.range v) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨L, hL⟩ := interpolate hx y
    have hm : L ∈ span K (Set.range g) := htop.symm ▸ Submodule.mem_top
    obtain ⟨c, he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨c, ?_⟩
    funext i
    rw [← hL i, ← he, Finset.sum_apply, LinearMap.sum_apply]
    rfl
  obtain ⟨κ, b, hb, he, hi⟩ := exists_linearIndependent' K v
  let _ : Finite κ := Finite.of_injective b hb
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← finrank_span_eq_card hi, he, hs, finrank_top, Module.finrank_pi]
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  let a : ι ↪ J := ⟨b ∘ e, hb.comp e.injective⟩
  let A : Matrix ι ι K := Matrix.of fun i j => f (a i) (x j)
  have hli : LinearIndependent K A.row := hi.comp e e.injective
  exact ⟨a, ((A.isUnit_iff_isUnit_det).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero⟩

omit [DecidableEq ι] in
/-- Multiplying the chosen rows by all group elements covers every index
exactly as many times as the number of columns. -/
theorem translate_count {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (e : ι ↪ G) (j : G) :
    (univ.filter fun b : G => j ∈ univ.image (fun i => b * e i)).card = Fintype.card ι := by
  let f := fun i => j * (e i)⁻¹
  have hi : Function.Injective f := fun _ _ h => e.injective (inv_injective (mul_left_cancel h))
  have he : (univ.filter fun b : G => j ∈ univ.image (fun i => b * e i)) = univ.image f := by
    ext b
    simp only [mem_filter, mem_univ, mem_image, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [f]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [f]⟩
  rw [he, card_image_of_injective _ hi, card_univ]

end Unity.ConjugateRows
