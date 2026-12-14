import UniformCount.LocalPFRNode

/-! Express the node estimate on one copy of the row labelling for each marginal. -/

open MeasureTheory ProbabilityTheory Function Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

local notation "𝔽" => ZMod 2

variable {Ω Γ α ι R : Type}

/-- Transport of observations by a bijection carrying one finite sample to another. -/
theorem ent_equiv {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (hm : ∀ w, w ∈ s ↔ e w ∈ t) (f : Γ → α) :
    ent s (fun w => f (e w)) = ent t f := by
  have hmi (w : Γ) : e.symm w ∈ s ↔ w ∈ t := by rw [hm, e.apply_symm_apply]
  have hcard : s.card = t.card := Finset.card_bij' (fun w _ => e w) (fun w _ => e.symm w)
    (fun w => (hm w).mp) (fun w => (hmi w).mpr) (fun w _ => e.symm_apply_apply w)
    (fun w _ => e.apply_symm_apply w)
  unfold ent mean
  rw [hcard]
  congr 2
  refine Finset.sum_bij' (fun w _ => e w) (fun w _ => e.symm w)
    (fun w => (hm w).mp) (fun w => (hmi w).mpr) (fun w _ => e.symm_apply_apply w)
    (fun w _ => e.apply_symm_apply w) ?_
  intro w _
  apply congrArg bitLog
  refine Finset.card_bij' (fun u _ => e u) (fun u _ => e.symm u) ?_ ?_
    (fun u _ => e.symm_apply_apply u) (fun u _ => e.apply_symm_apply u)
  · intro u hu
    obtain ⟨hu, he⟩ := mem_cell.mp hu
    exact mem_cell.mpr ⟨(hm u).mp hu, he⟩
  · intro u hu
    obtain ⟨hu, he⟩ := mem_cell.mp hu
    exact mem_cell.mpr ⟨(hmi u).mpr hu, by rw [e.apply_symm_apply, he]⟩

abbrev Draw (Ω R : Type) := Ω × (R → 𝔽)

def single (R : Type) [Fintype R] (s : Finset Ω) : Finset (Draw Ω R) := s ×ˢ univ

variable (row : Ω → ι → R)

def mask (w : Draw Ω R) : ι → 𝔽 := fun i => w.2 (row w.1 i)

variable [Fintype R] (s : Finset Ω)

@[simp] theorem mem_single (w : Draw Ω R) : w ∈ single R s ↔ w.1 ∈ s := by
  simp [single]

theorem ent_X_single (f : (ι → 𝔽) → α) :
    ent (sample R s) (fun w => f (X row w)) =
      ent (single R s) (fun w => f (mask row w)) := by
  let e : Scene Ω R ≃ Draw Ω R × (R → 𝔽) := (Equiv.prodAssoc _ _ _).symm
  let g := fun w => f (mask row w)
  have he : ∀ w, w ∈ sample R s ↔ e w ∈ single R s ×ˢ univ := by
    intro w
    simp [e]
  have hf := ent_prod_fst (s := single R s) (t := (univ : Finset (R → 𝔽))) univ_nonempty g
  exact (ent_equiv e he (fun w => g w.1)).trans hf

theorem ent_XX_single (f : (ι → 𝔽) × (ι → 𝔽) → α) :
    ent (sample R s ×ˢ sample R s) (fun w => f (X row w.1, X row w.2)) =
      ent (single R s ×ˢ single R s) (fun w => f (mask row w.1, mask row w.2)) := by
  let e : (Scene Ω R × Scene Ω R) ≃ (Draw Ω R × Draw Ω R) × (R → 𝔽) × (R → 𝔽) :=
    { toFun := fun w => (((w.1.1, w.1.2.1), (w.2.1, w.2.2.1)), w.1.2.2, w.2.2.2)
      invFun := fun w => ((w.1.1.1, w.1.1.2, w.2.1), (w.1.2.1, w.1.2.2, w.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let t := (univ : Finset ((R → 𝔽) × (R → 𝔽)))
  let g := fun w : Draw Ω R × Draw Ω R => f (mask row w.1, mask row w.2)
  have he : ∀ w, w ∈ sample R s ×ˢ sample R s ↔ e w ∈ (single R s ×ˢ single R s) ×ˢ t := by
    intro w
    simp [e, t]
  have hf := ent_prod_fst (s := single R s ×ˢ single R s) (t := t) univ_nonempty g
  exact (ent_equiv e he (fun w => g w.1)).trans hf

def singleK : ℝ :=
  doubling (single R s) (mask row) +
    (2 * ent (single R s) (mask row) - ent (sample R s) (XY row))

theorem K_eq_singleK : K row s = singleK row s := by
  have he : ent (sample R s) (X row) = ent (single R s) (mask row) :=
    ent_X_single row s id
  unfold K singleK doubling
  rw [he]
  have hp := ent_XX_single row s (fun p => p.1 + p.2)
  exact congrArg (fun x => x - ent (single R s) (mask row) +
    (2 * ent (single R s) (mask row) - ent (sample R s) (XY row))) hp

variable [Fintype ι] {s : Finset Ω}

/-- The single-mask form of the partition bound, with the two-mask sample
retained only for the joint entropy in the mutual information. -/
theorem exists_parts_single (hs : s.Nonempty) :
    ∃ P : Parts ι,
      ent (single R s) (fun w => P.res (mask row w)) ≤ 160 * singleK row s ∧
      |(P.parts.card : ℝ) - ent (single R s) (mask row)| +
        ent (single R s) (fun w => P.res (mask row w)) ≤ 320 * singleK row s := by
  obtain ⟨P, h⟩ := exists_parts row hs
  have he : ent (sample R s) (X row) = ent (single R s) (mask row) :=
    ent_X_single row s id
  rw [he, ent_X_single row s P.res, K_eq_singleK] at h
  exact ⟨P, h⟩

end
end UniformCount.LocalPFR
