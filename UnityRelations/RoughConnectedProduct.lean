module

public import UnityRelations.RoughConnectedTensor

/-! Independent products of two independent families of endpoint roots. -/

@[expose] public section
noncomputable section

namespace Unity.RoughConnected
open Finset Module Submodule
open scoped Classical

variable {n d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Prescribe coordinates and extend to maps of the ambient space. -/
theorem coordinate [DecidableEq ι] {x : ι → ℂ} (hi : LinearIndependent ℚ x) (i : ι) :
    ∃ L : ℂ →ₗ[ℚ] ℂ, ∀ j, L (x j) = if i = j then 1 else 0 := by
  let f := Fintype.linearCombination ℚ x
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  refine ⟨(Algebra.linearMap ℚ ℂ).comp ((LinearMap.proj i).comp g), fun j => ?_⟩
  have hj : g (x j) = Pi.single j 1 := by
    simpa only [f, LinearMap.comp_apply, LinearMap.id_apply,
      Fintype.linearCombination_apply_single, one_smul] using LinearMap.congr_fun hg (Pi.single j 1)
  by_cases he : i = j <;> simp [hj, he]

theorem dual (B : Finset ℂ) (hi : LinearIndepOn ℚ id (B : Set ℂ)) :
    ∃ L : B → ℂ →ₗ[ℚ] ℂ, ∀ i j : B, L i j.val = if i = j then 1 else 0 :=
  Classical.axiomOfChoice (coordinate (x := fun i : B => i.val) hi)

theorem product_independent (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    {x : ι → ℂ} {y : κ → ℂ} (hx : ∀ i, x i ^ n = 1) (hy : ∀ j, y j ^ d = 1)
    (hi : LinearIndependent ℚ x) (hj : LinearIndependent ℚ y) :
    LinearIndependent ℚ (fun p : ι × κ => x p.1 * y p.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  simp only [Rat.smul_def] at h
  rintro ⟨i, j⟩
  obtain ⟨L, hL⟩ := coordinate hi i
  have he := tensor_sum hn hd hc (x := fun p : ι × κ => x p.1)
    (y := fun p : ι × κ => y p.2) (fun p => hx p.1) (fun p => hy p.2) c h L
  rw [Fintype.sum_prod_type, Finset.sum_comm] at he
  apply Fintype.linearIndependent_iff.mp hj (fun k => c (i, k)) _ j
  simpa only [hL, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, mem_univ,
    ↓reduceIte, Rat.smul_def] using he

theorem rectangle {B C : Finset ℂ} (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hb : ∀ x ∈ B, x ^ n = 1) (hc' : ∀ x ∈ C, x ^ d = 1)
    (hi : LinearIndepOn ℚ id (B : Set ℂ)) (hj : LinearIndepOn ℚ id (C : Set ℂ)) :
    LinearIndepOn ℚ id (↑((B ×ˢ C).image (fun p => p.1 * p.2)) : Set ℂ) := by
  let f := fun p : B × C => p.1.val * p.2.val
  have hf : LinearIndependent ℚ f :=
    product_independent hn hd hc (x := fun x : B => x.val) (y := fun y : C => y.val)
      (fun x => hb _ x.property) (fun y => hc' _ y.property) hi hj
  have he : (↑((B ×ˢ C).image (fun p => p.1 * p.2)) : Set ℂ) = Set.range f := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hz
      exact ⟨(⟨x, (mem_product.mp h).1⟩, ⟨y, (mem_product.mp h).2⟩), rfl⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact mem_image.mpr ⟨(x.val, y.val), mem_product.mpr ⟨x.property, y.property⟩, rfl⟩
  rw [he]
  exact hf.linearIndepOn_id

end Unity.RoughConnected
