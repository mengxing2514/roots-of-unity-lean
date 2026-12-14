import UniformCount.FiniteEntropyBridge
import UniformCount.MeanCell

/-! Entropy, conditional entropy, and deterministic encodings on a finite sample. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Ω α β γ δ : Type}

/-- An encoding determines the observation if its fibres refine those of the observation. -/
theorem ent_le_of_factors {s : Finset Ω} {x : Ω → α} {y : Ω → β}
    (h : ∀ u ∈ s, ∀ v ∈ s, y u = y v → x u = x v) : ent s x ≤ ent s y := by
  unfold ent
  apply sub_le_sub_left
  apply mean_mono
  intro w hw
  apply bitLog_mono
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hv, he⟩ := mem_cell.mp hv
  exact mem_cell.mpr ⟨hv, h v hv w hw he⟩

theorem ent_eq_of_iff {s : Finset Ω} {x : Ω → α} {y : Ω → β}
    (h : ∀ u ∈ s, ∀ v ∈ s, x u = x v ↔ y u = y v) : ent s x = ent s y :=
  le_antisymm (ent_le_of_factors (fun u hu v hv => (h u hu v hv).mpr))
    (ent_le_of_factors (fun u hu v hv => (h u hu v hv).mp))

theorem ent_congr {s : Finset Ω} {x y : Ω → α} (h : ∀ u ∈ s, x u = y u) :
    ent s x = ent s y :=
  ent_eq_of_iff fun u hu v hv => by rw [h u hu, h v hv]

theorem ent_comp_le (s : Finset Ω) (x : Ω → α) (f : α → β) :
    ent s (f ∘ x) ≤ ent s x :=
  ent_le_of_factors fun _ _ _ _ h => congrArg f h

theorem ent_comp_eq_of_injective (s : Finset Ω) (x : Ω → α) (f : α → β)
    (hf : Function.Injective f) : ent s (f ∘ x) = ent s x :=
  ent_eq_of_iff fun _ _ _ _ => hf.eq_iff

theorem ent_pair_comm (s : Finset Ω) (x : Ω → α) (y : Ω → β) :
    ent s (fun w => (x w, y w)) = ent s (fun w => (y w, x w)) :=
  ent_eq_of_iff fun _ _ _ _ => by simp [and_comm]

theorem ent_pair_assoc (s : Finset Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) :
    ent s (fun w => ((x w, y w), z w)) = ent s (fun w => (x w, y w, z w)) :=
  ent_eq_of_iff fun _ _ _ _ => by simp [and_assoc]

theorem ent_pair (s : Finset Ω) (x : Ω → α) (y : Ω → β) :
    ent s (fun w => (x w, y w)) = ent s y + cond s x y := by
  unfold cond
  abel

theorem cond_nonneg (s : Finset Ω) (x : Ω → α) (z : Ω → β) : 0 ≤ cond s x z :=
  sub_nonneg.mpr (ent_le_of_factors fun _ _ _ _ he => congrArg Prod.snd he)

@[simp] theorem cond_empty (x : Ω → α) (z : Ω → β) : cond ∅ x z = 0 := by
  simp [cond]

theorem cond_chain (s : Finset Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) :
    cond s (fun w => (x w, y w)) z = cond s y z + cond s x (fun w => (y w, z w)) := by
  unfold cond
  rw [ent_pair_assoc]
  abel

/-- Conditional entropy is the average entropy within the conditioning cells. -/
theorem cond_eq_mean (s : Finset Ω) (x : Ω → α) (z : Ω → β) :
    cond s x z = mean s (fun w => ent (cell s z w) x) := by
  let F : Ω → ℝ := fun v => bitLog (cell s (fun u => (x u, z u)) v).card
  have hm : mean s (fun w => mean (cell s z w) (fun v =>
      bitLog (cell (cell s z w) x v).card)) = mean s F := by
    rw [← mean_cell s z F]
    refine mean_congr fun w _ => mean_congr fun v hv => ?_
    dsimp only [F]
    rw [← cell_eq_of_mem hv, cell_cell]
  unfold cond ent
  rw [mean_sub, hm]
  unfold F
  ring

theorem cond_pair_eq_mean (s : Finset Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) :
    cond s x (fun w => (y w, z w)) = mean s (fun w => cond (cell s z w) x y) := by
  have h := cond_chain s x y z
  rw [cond_eq_mean s _ z, cond_eq_mean s y z] at h
  simp only [cond, mean_sub] at h ⊢
  linarith

/-- Additional conditioning can only reduce entropy. -/
theorem cond_pair_le (s : Finset Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) :
    cond s x (fun w => (y w, z w)) ≤ cond s x z := by
  rw [cond_pair_eq_mean, cond_eq_mean]
  exact mean_mono fun _ _ => cond_le_ent _ _ _

theorem cond_le_of_factors {s : Finset Ω} {x : Ω → α} {y : Ω → β} {z : Ω → γ}
    (h : ∀ u ∈ s, ∀ v ∈ s, y u = y v → x u = x v) :
    cond s x z ≤ cond s y z := by
  rw [cond_eq_mean, cond_eq_mean]
  exact mean_mono fun w _ => ent_le_of_factors
    fun u hu v hv => h _ (cell_subset s z w hu) _ (cell_subset s z w hv)

theorem cond_eq_of_iff_right {s : Finset Ω} {x : Ω → α} {y : Ω → β} {z : Ω → γ}
    (h : ∀ u ∈ s, ∀ v ∈ s, y u = y v ↔ z u = z v) : cond s x y = cond s x z := by
  unfold cond
  rw [ent_eq_of_iff h]
  refine congrArg (· - ent s z) (ent_eq_of_iff ?_)
  intro u hu v hv
  simp only [Prod.mk.injEq, h u hu v hv]

theorem cond_anti_of_factors {s : Finset Ω} {x : Ω → α} {y : Ω → β} {z : Ω → γ}
    (h : ∀ u ∈ s, ∀ v ∈ s, y u = y v → z u = z v) : cond s x y ≤ cond s x z := by
  refine le_trans (le_of_eq ?_) (cond_pair_le s x y z)
  refine cond_eq_of_iff_right ?_
  intro u hu v hv
  simp only [Prod.mk.injEq]
  exact ⟨fun he => ⟨he, h u hu v hv he⟩, And.left⟩

theorem cond_pair_le_add (s : Finset Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) :
    cond s (fun w => (x w, y w)) z ≤ cond s x z + cond s y z := by
  rw [cond_chain, add_comm]
  exact add_le_add_left (cond_pair_le s x y z) _

end
end UniformCount
