module

public import UnityRelations.DividedRowsDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Keeping a prescribed set of columns

A square family of independent rows spans the full coordinate space.
After restriction to any prescribed distinct columns, a subset of the
rows therefore forms an invertible square minor.
-/

@[expose] public section
noncomputable section

namespace Unity.IsotropicMinor

open Submodule Module Finset

theorem extract {J I D : Type} [Fintype J] [Fintype I] [Fintype D] [DecidableEq D]
    (y : J → I → ℂ) (h : LinearIndependent ℂ y) (hc : Fintype.card J = Fintype.card I)
    (p : D ↪ I) :
    ∃ a : D ↪ J, (Matrix.of fun i j => y (a i) (p j)).det ≠ 0 := by
  classical
  have ht : span ℂ (Set.range y) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_pi, finrank_span_eq_card h, hc]
  let v : J → D → ℂ := fun b i => y b (p i)
  have hs : span ℂ (Set.range v) = ⊤ := by
    apply top_unique
    intro z _
    have hm : Function.extend p z 0 ∈ span ℂ (Set.range y) := ht.symm ▸ Submodule.mem_top
    obtain ⟨c, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨c, ?_⟩
    funext i
    simpa only [v, Finset.sum_apply, Pi.smul_apply, p.injective.extend_apply] using congrFun he (p i)
  obtain ⟨κ, b, hb, he, hi⟩ := exists_linearIndependent' ℂ v
  let _ : Finite κ := Finite.of_injective b hb
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card D := by
    rw [← finrank_span_eq_card hi, he, hs, finrank_top, Module.finrank_pi]
  let e : D ≃ κ := Fintype.equivOfCardEq hcard.symm
  let a : D ↪ J := ⟨b ∘ e, hb.comp e.injective⟩
  let M : Matrix D D ℂ := Matrix.of fun i j => y (a i) (p j)
  have hli : LinearIndependent ℂ M.row := hi.comp e e.injective
  exact ⟨a, ((M.isUnit_iff_isUnit_det).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero⟩

variable {r u : ℕ}

/-- Keep the full constant block and the same prescribed columns of each
of the two derivative blocks. -/
def columns (e : Fin u ↪ Fin r) : DividedRows.A r u ↪ Fin 3 × Fin r where
  toFun := Sum.elim (fun i => (0, i)) (fun i => (i.1.succ, e i.2))
  inj' := by
    rintro (i | ⟨a,i⟩) (j | ⟨b,j⟩) h
    · exact congrArg Sum.inl (congrArg Prod.snd h)
    · exact False.elim (Fin.succ_ne_zero b (congrArg Prod.fst h).symm)
    · exact False.elim (Fin.succ_ne_zero a (congrArg Prod.fst h))
    · exact congrArg Sum.inr (Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
        (e.injective (congrArg Prod.snd h)))

end Unity.IsotropicMinor
end
