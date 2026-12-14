import UniformCount.LocalPFR
import UniformCount.FiniteEntropyCode

/-!
Two independent row masks above an arbitrary finite sample. The latent variable
may choose any map from slots to rows, with repetitions and unused rows allowed.
-/

open MeasureTheory ProbabilityTheory Function Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

local notation "𝔽" => ZMod 2

variable {Ω Γ α ι R : Type}

/-- A permutation preserving the sample preserves the entropy of every observation. -/
theorem ent_involution {s : Finset Ω} (e : Ω → Ω) (he : Involutive e)
    (hm : ∀ w ∈ s, e w ∈ s) (f : Ω → α) :
    ent s (fun w => f (e w)) = ent s f := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace ↥s := ⊤
  let _ : MeasurableSpace α := ⊤
  let E : ↥s ≃ ↥s :=
    { toFun := fun w => ⟨e w, hm w w.property⟩
      invFun := fun w => ⟨e w, hm w w.property⟩
      left_inv := fun w => Subtype.ext (he w)
      right_inv := fun w => Subtype.ext (he w) }
  have hmap : (FairSum.unif ↥s).map E = FairSum.unif ↥s := by
    rw [FairSum.unif, map_uniformOn (measurable_of_countable _) E.injective,
      Set.image_univ, E.surjective.range_eq]
  rw [ent_eq_entropy hs, ent_eq_entropy hs f]
  have hid : IdentDistrib E id (FairSum.unif ↥s) (FairSum.unif ↥s) :=
    ⟨(measurable_of_countable _).aemeasurable, aemeasurable_id, by rw [hmap, Measure.map_id]⟩
  exact congrArg (· / Real.log 2)
    (hid.comp (measurable_of_countable (fun w : ↥s => f w.val))).entropy_congr

theorem ent_prod_fst {s : Finset Ω} {t : Finset Γ} (ht : t.Nonempty) (f : Ω → α) :
    ent (s ×ˢ t) (fun w => f w.1) = ent s f := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let _ : MeasurableSpace ↥s := ⊤
  let _ : MeasurableSpace ↥t := ⊤
  let _ : MeasurableSpace α := ⊤
  let _ : Nonempty ↥t := ht.to_subtype
  rw [ent_prod_unif hs ht, ent_eq_entropy hs]
  exact congrArg (· / Real.log 2) (identDistrib_comp_fst
    (measurable_of_countable (fun w : ↥s => f w.val)) (FairSum.unif ↥s)
    (FairSum.unif ↥t)).entropy_congr

abbrev Scene (Ω R : Type) := Ω × (R → 𝔽) × (R → 𝔽)

/-- The latent observation and two independent fair row labellings. -/
def sample (R : Type) [Fintype R] (s : Finset Ω) : Finset (Scene Ω R) :=
  s ×ˢ (univ ×ˢ univ)

variable (row : Ω → ι → R)

def X (w : Scene Ω R) : ι → 𝔽 := fun i => w.2.1 (row w.1 i)

def Y (w : Scene Ω R) : ι → 𝔽 := fun i => w.2.2 (row w.1 i)

variable [Fintype R] {s : Finset Ω}

@[simp] theorem mem_sample (w : Scene Ω R) : w ∈ sample R s ↔ w.1 ∈ s := by
  simp [sample]

theorem sample_nonempty (R : Type) [Fintype R] (hs : s.Nonempty) :
    (sample R s).Nonempty :=
  hs.product (univ_nonempty.product univ_nonempty)

/-- Exchange the two independent masks. -/
theorem ent_Y (s : Finset Ω) (f : (ι → 𝔽) → α) :
    ent (sample R s) (fun w => f (Y row w)) =
      ent (sample R s) (fun w => f (X row w)) :=
  ent_involution (s := sample R s) (fun w => (w.1, w.2.2, w.2.1))
    (fun _ => rfl) (by intro w; simp) (fun w => f (X row w))

private abbrev Extra (Ω R : Type) := Scene Ω R × (R → 𝔽)

private def Z (w : Extra Ω R) : ι → 𝔽 := fun i => w.2 (row w.1.1 i)

/-- Swapping the fresh row bits with the first labelling leaves the sample invariant. -/
private theorem ent_Z (s : Finset Ω) (f : (ι → 𝔽) → α) :
    ent (sample R s ×ˢ univ) (fun w => f (Z row w)) =
      ent (sample R s) (fun w => f (X row w)) := by
  let e : Extra Ω R → Extra Ω R :=
    fun w => ((w.1.1, w.2, w.1.2.2), w.1.2.1)
  have h := ent_involution (s := sample R s ×ˢ (univ : Finset (R → 𝔽))) e
    (fun _ => rfl) (by intro w; simp [e]) (fun w => f (X row w.1))
  have h' := ent_prod_fst (s := sample R s) (t := (univ : Finset (R → 𝔽)))
    univ_nonempty (fun w => f (X row w))
  exact h.trans h'

/-- A fresh row labelling may be translated by any known row mask. -/
private theorem ent_shift (s : Finset Ω) (t : Scene Ω R → R → 𝔽) (f : (ι → 𝔽) → α) :
    ent (sample R s ×ˢ univ) (fun w : Extra Ω R =>
        f (Z row w + fun i => t w.1 (row w.1.1 i))) =
      ent (sample R s) (fun w => f (X row w)) := by
  let e : Extra Ω R → Extra Ω R := fun w => (w.1, w.2 + t w.1)
  have he : Involutive e := by
    intro w
    refine Prod.ext rfl ?_
    change w.2 + t w.1 + t w.1 = w.2
    rw [← ZModModule.sub_eq_add, add_sub_cancel_right]
  exact (ent_involution (s := sample R s ×ˢ univ) e he (by intro w; simp [e])
    (fun w => f (Z row w))).trans (ent_Z row s f)

/-- Recover a row mask from an independent fair mask and its translate. -/
theorem ent_row_mask_le (s : Finset Ω) (V : Submodule 𝔽 (ι → 𝔽))
    (t : Scene Ω R → R → 𝔽) :
    ent (sample R s) (fun w => V.mkQ (fun i => t w (row w.1 i))) ≤
      2 * ent (sample R s) (fun w => V.mkQ (X row w)) := by
  let M : Scene Ω R → ι → 𝔽 := fun w i => t w (row w.1 i)
  let S := sample R s ×ˢ (univ : Finset (R → 𝔽))
  let A : Extra Ω R → _ := fun w => V.mkQ (Z row w + M w.1)
  let B : Extra Ω R → _ := fun w => V.mkQ (Z row w)
  have ha : ent S A = ent (sample R s) (fun w => V.mkQ (X row w)) :=
    ent_shift row s t V.mkQ
  have hb : ent S B = ent (sample R s) (fun w => V.mkQ (X row w)) :=
    ent_Z row s V.mkQ
  have hf : ent S (fun w => V.mkQ (M w.1)) = ent (sample R s) (fun w => V.mkQ (M w)) :=
    ent_prod_fst (s := sample R s) (t := (univ : Finset (R → 𝔽)))
      univ_nonempty (fun w => V.mkQ (M w))
  have hd : ent S (fun w => V.mkQ (M w.1)) ≤ ent S (fun w => (A w, B w)) := by
    apply ent_le_of_factors
    intro u _ v _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    dsimp only [A, B] at h₁ h₂
    rw [map_add, map_add, h₂] at h₁
    exact add_left_cancel h₁
  have h := hd.trans (ent_pair_le_add S A B)
  rw [ha, hb, hf, ← two_mul] at h
  exact h

def L (V : Submodule 𝔽 (ι → 𝔽)) (w : Scene Ω R) :=
  (V.mkQ (X row w), V.mkQ (Y row w), V.mkQ (X row w * Y row w))

theorem ent_L_le (s : Finset Ω) (V : Submodule 𝔽 (ι → 𝔽)) :
    ent (sample R s) (L row V) ≤ 4 * ent (sample R s) (fun w => V.mkQ (X row w)) := by
  let S := sample R s
  let A := fun w => V.mkQ (X row w)
  let B := fun w => V.mkQ (Y row w)
  let C := fun w => V.mkQ (X row w * Y row w)
  have hB : ent S B = ent S A := ent_Y row s V.mkQ
  have hC : ent S C ≤ 2 * ent S A :=
    ent_row_mask_le row s V (fun w => w.2.1 * w.2.2)
  exact (ent_pair_le_add S A (fun w => (B w, C w))).trans (by
    change ent S A + ent S (fun w => (B w, C w)) ≤ 4 * ent S A
    linarith only [hB, hC, ent_pair_le_add S B C])

end
end UniformCount.LocalPFR
