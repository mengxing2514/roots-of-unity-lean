import UniformCount.FiniteEntropy

/-!
Coding with side information on a uniform finite sample.  Decoding and
support bounds are required only for outcomes in the given sample.
-/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Ω α β γ δ : Type}

theorem ent_eq_bitLog_of_injOn {s : Finset Ω} {x : Ω → α} (h : Set.InjOn x s) :
    ent s x = bitLog s.card := by
  have hc (w : Ω) (hw : w ∈ s) : cell s x w = {w} := by
    ext v
    rw [mem_cell, Finset.mem_singleton]
    exact ⟨fun hv => h hv.1 hw hv.2, by rintro rfl; exact ⟨hw, rfl⟩⟩
  have hm : mean s (fun w => bitLog (cell s x w).card) = mean s (fun _ => 0) := by
    exact mean_congr fun w hw => by simp [hc w hw]
  rw [ent, hm, mean_zero, sub_zero]

@[simp] theorem ent_id (s : Finset Ω) : ent s id = bitLog s.card :=
  ent_eq_bitLog_of_injOn (fun _ _ _ _ h => h)

@[simp] theorem ent_const (s : Finset Ω) (a : α) : ent s (fun _ => a) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc (w : Ω) : cell s (fun _ => a) w = s := by ext; simp [mem_cell]
  simp only [ent, hc, mean_const hs, sub_self]

theorem ent_eq_zero_of_constant {s : Finset Ω} {x : Ω → α}
    (h : ∀ u ∈ s, ∀ v ∈ s, x u = x v) : ent s x = 0 := by
  rw [← ent_const s ()]
  exact ent_eq_of_iff fun u hu v hv => iff_of_true (h u hu v hv) rfl

theorem cond_eq_zero_of_factors {s : Finset Ω} {x : Ω → α} {z : Ω → γ}
    (h : ∀ u ∈ s, ∀ v ∈ s, z u = z v → x u = x v) : cond s x z = 0 := by
  unfold cond
  apply sub_eq_zero.mpr
  refine ent_eq_of_iff fun u hu v hv => ?_
  simp only [Prod.mk.injEq]
  exact ⟨And.right, fun he => ⟨h u hu v hv he, he⟩⟩

@[simp] theorem cond_self (s : Finset Ω) (x : Ω → α) : cond s x x = 0 :=
  cond_eq_zero_of_factors fun _ _ _ _ h => h

@[simp] theorem cond_const (s : Finset Ω) (a : α) (z : Ω → γ) :
    cond s (fun _ => a) z = 0 :=
  cond_eq_zero_of_factors fun _ _ _ _ _ => rfl

theorem cond_given_const (s : Finset Ω) (x : Ω → α) (c : γ) :
    cond s x (fun _ => c) = ent s x := by
  rw [cond, ent_const, sub_zero]
  exact ent_eq_of_iff fun _ _ _ _ => by simp

/-- If the message `y`, together with `z`, determines `x`, the required
conditional information is no larger than that of the message. -/
theorem cond_le_of_decodes {s : Finset Ω} {x : Ω → α} {y : Ω → β} {z : Ω → γ}
    (h : ∀ u ∈ s, ∀ v ∈ s, z u = z v → y u = y v → x u = x v) :
    cond s x z ≤ cond s y z := by
  unfold cond
  apply sub_le_sub_right
  refine ent_le_of_factors fun u hu v hv he => ?_
  have hz := congrArg Prod.snd he
  exact Prod.ext (h u hu v hv hz (congrArg Prod.fst he)) hz

theorem cond_le_bitLog_image (s : Finset Ω) (x : Ω → α) (z : Ω → γ) :
    cond s x z ≤ bitLog (s.image x).card :=
  (cond_le_ent _ _ _).trans (ent_le_bitLog_image _ _)

theorem cond_le_mean_bitLog_image (s : Finset Ω) (x : Ω → α) (z : Ω → γ) :
    cond s x z ≤ mean s (fun w => bitLog ((cell s z w).image x).card) := by
  rw [cond_eq_mean]
  exact mean_mono fun _ _ => ent_le_bitLog_image _ _

theorem ent_le_bitLog_of_mapsTo {s : Finset Ω} {x : Ω → α} {t : Finset α}
    (h : ∀ w ∈ s, x w ∈ t) : ent s x ≤ bitLog t.card := by
  apply (ent_le_bitLog_image s x).trans
  apply bitLog_mono
  exact Finset.card_le_card (Finset.image_subset_iff.mpr h)

theorem cond_le_mean_bitLog_of_support {s : Finset Ω} {x : Ω → α} {z : Ω → γ}
    (t : Ω → Finset α)
    (h : ∀ w ∈ s, ∀ v ∈ s, z v = z w → x v ∈ t w) :
    cond s x z ≤ mean s (fun w => bitLog (t w).card) := by
  rw [cond_eq_mean]
  refine mean_mono fun w hw => ent_le_bitLog_of_mapsTo ?_
  intro v hv
  obtain ⟨hv, he⟩ := mem_cell.mp hv
  exact h w hw v hv he

/-- A code may depend on the side information.  The number of possible
messages can vary with each cell; no maximum over all cells is needed. -/
theorem cond_le_mean_bitLog_of_decodes {s : Finset Ω} {x : Ω → α} {z : Ω → γ}
    (y : Ω → β) (t : Ω → Finset β)
    (hdec : ∀ u ∈ s, ∀ v ∈ s, z u = z v → y u = y v → x u = x v)
    (hsup : ∀ w ∈ s, ∀ v ∈ s, z v = z w → y v ∈ t w) :
    cond s x z ≤ mean s (fun w => bitLog (t w).card) :=
  (cond_le_of_decodes hdec).trans (cond_le_mean_bitLog_of_support t hsup)

theorem cond_id_eq_mean_bitLog_cell (s : Finset Ω) (z : Ω → γ) :
    cond s id z = mean s (fun w => bitLog (cell s z w).card) := by
  simp only [cond_eq_mean, ent_id]

theorem cond_le_mean_bitLog_cell (s : Finset Ω) (x : Ω → α) (z : Ω → γ) :
    cond s x z ≤ mean s (fun w => bitLog (cell s z w).card) := by
  rw [cond_eq_mean]
  exact mean_mono fun _ _ => ent_le_bitLog_card _ _

/-- An observation with constant fibre size is uniform on its image. -/
theorem ent_eq_bitLog_image_of_const_card {s : Finset Ω} {x : Ω → α} {n : ℕ}
    (h : ∀ w ∈ s, (cell s x w).card = n) : ent s x = bitLog (s.image x).card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : n ≠ 0 := by
    obtain ⟨w, hw⟩ := hs
    rw [← h w hw]
    exact (Finset.card_pos.mpr ⟨w, cell_mem x hw⟩).ne'
  have hcard : s.card = (s.image x).card * n := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image x) (g := x)
      (fun w hw => Finset.mem_image_of_mem x hw) (fun _ => (1 : ℕ))
    have he : ∑ a ∈ s.image x, ∑ w ∈ s with x w = a, (1 : ℕ) =
        ∑ _ ∈ s.image x, n := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← h w hw]
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter, mem_cell]
    rw [he] at hf
    simpa using hf.symm
  have hm : mean s (fun w => bitLog (cell s x w).card) = mean s (fun _ => bitLog n) :=
    mean_congr fun w hw => congrArg bitLog (h w hw)
  have hi : ((s.image x).card : ℝ) ≠ 0 := by exact_mod_cast (hs.image x).card_pos.ne'
  rw [ent, hm, mean_const hs, hcard]
  unfold bitLog
  rw [Nat.cast_mul, Real.log_mul hi (by exact_mod_cast hn)]
  ring

end
end UniformCount
