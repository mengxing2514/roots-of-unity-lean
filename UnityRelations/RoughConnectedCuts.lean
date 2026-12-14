module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.Data.Finset.Powerset

/-!
A rational linear projection which separates two nonempty sets of vectors
obstructs a minimal relation. Conversely, if none exists, finite subspace
avoidance supplies a relation which passes all nontrivial cuts at once.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughConnected
open Finset Submodule
open scoped Classical

variable {S : Finset ℂ}

private def total (S : Finset ℂ) : (ℂ → ℚ) →ₗ[ℚ] ℂ :=
  ∑ x ∈ S, (LinearMap.proj x : (ℂ → ℚ) →ₗ[ℚ] ℚ).smulRight x

private theorem total_apply (S : Finset ℂ) (b : ℂ → ℚ) :
    total S b = ∑ x ∈ S, (b x : ℂ) * x := by
  simp only [total, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Rat.smul_def]

private theorem total_single (S : Finset ℂ) (x : ℂ) :
    total S (Pi.single x 1) = if x ∈ S then x else 0 := by
  rw [total_apply]
  by_cases hx : x ∈ S
  · rw [sum_eq_single_of_mem x hx, Pi.single_eq_same, Rat.cast_one, one_mul, ite_eq_left hx]
    intro y _ hy
    rw [Pi.single_eq_of_ne hy, Rat.cast_zero, zero_mul]
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun y hy => by
      rw [Pi.single_eq_of_ne (show y ≠ x from fun h => hx (h ▸ hy)), Rat.cast_zero, zero_mul]

/-- If every relation vanishes on a cut, that partial sum descends to a
rational linear map on the span. Extend this map to all complex numbers. -/
private theorem cut_map (T : Finset ℂ) (h : LinearMap.ker (total S) ≤ LinearMap.ker (total T)) :
    ∃ L : ℂ →ₗ[ℚ] ℂ, ∀ x ∈ S, L x = if x ∈ T then x else 0 := by
  let f := total S
  let g := total T
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L, hL⟩ := (g.comp r).exists_extend
  have he (c : ℂ → ℚ) : L (f c) = g c := by
    have ha : f (r (f.rangeRestrict c)) = f c :=
      congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict c))
    have hd : g (r (f.rangeRestrict c) - c) = 0 :=
      h (show r (f.rangeRestrict c) - c ∈ LinearMap.ker f from
        LinearMap.mem_ker.mpr (by rw [map_sub, ha, sub_self]))
    rw [map_sub, sub_eq_zero] at hd
    exact (LinearMap.congr_fun hL (f.rangeRestrict c)).trans hd
  refine ⟨L, fun x hx => ?_⟩
  simpa only [f, g, total_single, hx, ↓reduceIte] using he (Pi.single x 1)

/-- A cut of the chosen set is forced to be empty or full whenever a
rational linear map acts as the identity on it and as zero elsewhere. -/
def NoCut (S : Finset ℂ) : Prop :=
  ∀ T : Finset ℂ, T ⊆ S → T.Nonempty → ∀ L : ℂ →ₗ[ℚ] ℂ,
    (∀ x ∈ S, L x = if x ∈ T then x else 0) → T = S

theorem connected_of_noCut (hne : S.Nonempty) (h : NoCut S) : Connected S := by
  refine ⟨hne, ?_⟩
  by_cases h1 : S.card = 1
  · exact Or.inl h1
  right
  let J := {T : Finset ℂ // T ⊆ S ∧ T.Nonempty ∧ T ≠ S}
  let _ : Finite J := Finite.of_injective
    (fun t : J => (⟨t.val, mem_powerset.mpr t.property.1⟩ : S.powerset))
    (fun _ _ he => Subtype.ext (congrArg (fun a : S.powerset => a.val) he))
  let H := LinearMap.ker (total S)
  let p (t : J) := LinearMap.ker ((total t.val).domRestrict H)
  have hp (t : J) : p t ≠ ⊤ := by
    intro htop
    have hle : H ≤ LinearMap.ker (total t.val) := by
      intro b hb
      change (⟨b, hb⟩ : H) ∈ p t
      rw [htop]
      trivial
    obtain ⟨L, hL⟩ := cut_map t.val hle
    exact t.property.2.2 (h t.val t.property.1 t.property.2.1 L hL)
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  have hall (T : Finset ℂ) (ht : T ⊆ S) (hnt : T.Nonempty) (hne : T ≠ S) :
      (∑ x ∈ T, (b.val x : ℂ) * x) ≠ 0 := by
    rw [← total_apply]
    exact hb ⟨T, ht, hnt, hne⟩
  refine ⟨b.val, ?_, ?_, hall⟩
  · intro x hx hzero
    have hne' : ({x} : Finset ℂ) ≠ S := fun he => h1 (by rw [← he, card_singleton])
    exact hall {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _) hne' (by simp [hzero])
  · rw [← total_apply]
    exact b.property

theorem Connected.noCut (hS : Connected S) : NoCut S := by
  intro T ht hnt L hL
  rcases hS.2 with h1 | ⟨b, _, hb, hn⟩
  · exact eq_of_subset_of_card_le ht (by rw [h1]; exact card_pos.mpr hnt)
  by_contra hne
  apply hn T ht hnt hne
  have he := congrArg L hb
  simp only [← Rat.smul_def, map_sum, map_smul, map_zero] at he
  calc
    _ = ∑ x ∈ T, b x • L x :=
      sum_congr rfl fun x hx => by rw [hL x (ht hx), ite_eq_left hx, Rat.smul_def]
    _ = ∑ x ∈ S, b x • L x := by
      apply sum_subset ht
      intro x hx hn'
      rw [hL x hx, ite_eq_right hn', smul_zero]
    _ = 0 := he

end Unity.RoughConnected
