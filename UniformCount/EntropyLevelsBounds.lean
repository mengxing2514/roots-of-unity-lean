import UniformCount.EntropyLevelsBudget

/-! Bounds valid also at the initial observation, before any bits have been drawn. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial
open LocalPFR

variable {Ω ι R K S G : Type}

section Local

variable [Fintype R] (row : Ω → ι → R) (s : Finset Ω)

theorem maskInfo_le_maskEnt : maskInfo row s ≤ maskEnt row s := by
  have hx : ent (sample R s) (X row) = maskEnt row s := ent_X_single row s id
  have hp : ent (sample R s) (X row) ≤ ent (sample R s) (XY row) :=
    ent_le_of_factors fun _ _ _ _ h => congrArg Prod.fst h
  unfold maskInfo
  linarith

variable [Fintype ι]

theorem maskGrowth_add_maskEnt_le :
    maskGrowth row s + maskEnt row s ≤ Fintype.card ι := by
  unfold maskGrowth maskEnt doubling
  rw [sub_add_cancel]
  exact (ent_le_bitLog_image _ _).trans
    ((bitLog_mono (card_le_univ _)).trans (bitLog_card_bits ι).le)

theorem localK_le_card : LocalPFR.K row s ≤ Fintype.card ι := by
  rw [localK_eq]
  exact (add_le_add_right (maskInfo_le_maskEnt row s) _).trans (maskGrowth_add_maskEnt_le row s)

theorem maskGrowth_nonneg : 0 ≤ maskGrowth row s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [maskGrowth, doubling, single]
  have ht : (single R s).Nonempty := hs.product univ_nonempty
  let _ : Nonempty ↥(single R s) := ht.to_subtype
  let _ : MeasurableSpace ↥(single R s) := ⊤
  let _ : MeasurableSpace (ι → Bit) := ⊤
  rw [maskGrowth, doubling, ← LocalPFR.rdist_self ht (mask row)]
  exact div_nonneg (rdist_nonneg (measurable_of_countable _) (measurable_of_countable _))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

end Local

variable [Fintype K] [Fintype S] [Fintype G] [Mul G]

theorem levelGrowth_nonneg (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    0 ≤ levelGrowth R a z j :=
  mean_nonneg fun _ _ => maskGrowth_nonneg _ _

theorem levelInfo_le_levelK (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    levelInfo R a z j ≤ levelK R a z j := by
  rw [levelK_eq]
  exact le_add_of_nonneg_left (levelGrowth_nonneg _ _ _ _)

theorem levelK_nonneg (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    0 ≤ levelK R a z j :=
  (levelInfo_nonneg R a z j).trans (levelInfo_le_levelK R a z j)

theorem levelK_le_slots (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    levelK R a z j ≤ slotCount R K := by
  rcases (univ : Finset (World R K S G (Word j))).eq_empty_or_nonempty with hs | hs
  · rw [levelK, hs, mean_empty]
    unfold slotCount
    positivity
  rw [levelK, ← mean_const hs (slotCount R K)]
  refine mean_mono fun w _ => ?_
  simpa only [Fintype.card_prod, Nat.cast_mul, slotCount] using
    localK_le_card (src a) (prior a z w)

theorem rate_drop_le_levelK (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) :
    slotCount R K * (rate R a z j - rate R a z (j+1)) ≤ levelK R a z j := by
  rw [rate_drop]
  exact levelInfo_le_levelK R a z j

end UniformCount.Trial
