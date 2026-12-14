import UniformCount.EntropyLevels

/-! A fresh bit conditioned on the past, and two bits with the same hidden rows. -/
noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial
open LocalPFR

variable {Ω Γ α β ι R K S G C : Type}

/-- Condition a product experiment on a function of the first input. -/
theorem cond_prod_fst {s : Finset Ω} {t : Finset Γ} (ht : t.Nonempty)
    (x : Ω → α) (y : Ω × Γ → β) :
    cond (s ×ˢ t) y (fun p => x p.1) =
      mean s (fun w => ent ((cell s x w) ×ˢ t) y) := by
  rw [cond_eq_mean, mean_product]
  refine mean_congr fun w _ => ?_
  refine (mean_congr ?_).trans (mean_const ht _)
  intro v _
  apply congrArg (fun u => ent u y)
  ext q
  simp only [mem_cell, mem_product]
  tauto

theorem ent_prod_snd {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (f : Γ → α) :
    ent (s ×ˢ t) (fun p => f p.2) = ent t f := by
  have h : ∀ p, p ∈ s ×ˢ t ↔ Equiv.prodComm Ω Γ p ∈ t ×ˢ s := by
    intro p
    simp [and_comm]
  exact (ent_equiv (Equiv.prodComm Ω Γ) h (fun p => f p.1)).trans (ent_prod_fst hs f)

/-- First choosing a cell by a uniform point, and then a uniform point
in that cell, gives the original uniform law.  An auxiliary independent
coordinate is kept explicit. -/
theorem mean_over_cells_prod (s : Finset Ω) (t : Finset Γ) (x : Ω → α)
    (f : Finset Ω → Ω × Γ → ℝ) :
    mean s (fun w => mean (cell s x w ×ˢ t) (f (cell s x w))) =
      mean (s ×ˢ t) (fun p => f (cell s x p.1) p) := by
  rw [mean_product, ← mean_cell s x (fun w => mean t (fun v => f (cell s x w) (w,v)))]
  refine mean_congr fun w _ => ?_
  rw [mean_product]
  exact mean_congr fun v hv => by rw [cell_eq_of_mem hv]

theorem mean_prod_fst {s : Finset Ω} {t : Finset Γ} (ht : t.Nonempty) (f : Ω → ℝ) :
    mean (s ×ˢ t) (fun p => f p.1) = mean s f := by
  simp only [mean_product, mean_const ht]

section Local

variable [Fintype R] (row : Ω → ι → R) (s : Finset Ω)

/-- Entropy of one random mask under a local posterior. -/
def maskEnt : ℝ := ent (single R s) (mask row)

/-- Mutual information of two masks with the same underlying partition. -/
def maskInfo : ℝ := 2 * maskEnt row s - ent (sample R s) (XY row)

/-- Self doubling entropy for the local mask. -/
def maskGrowth : ℝ := doubling (single R s) (mask row)

theorem localK_eq : LocalPFR.K row s = maskGrowth row s + maskInfo row s :=
  K_eq_singleK row s

theorem maskInfo_nonneg : 0 ≤ maskInfo row s := by
  have h := ent_pair_le_add (sample R s) (X row) (Y row)
  have hy : ent (sample R s) (Y row) = ent (sample R s) (X row) := ent_Y row s id
  have hx : ent (sample R s) (X row) = maskEnt row s := ent_X_single row s id
  rw [hy, hx, ← two_mul] at h
  exact sub_nonneg.mpr h

/-- The posterior after the first mask is observed. -/
def post (p : Draw Ω R) : Finset (Draw Ω R) :=
  cell (single R s) (mask row) p

/-- The augmented experiment keeps the old hidden partition. -/
def liftRow (p : Draw Ω R) : ι → R := row p.1

theorem ent_scene :
    ent (single R s ×ˢ (univ : Finset (R → Bit)))
      (fun p => (mask row p.1, mask (liftRow row) p)) = ent (sample R s) (XY row) := by
  let e := Equiv.prodAssoc Ω (R → Bit) (R → Bit)
  have h : ∀ p, p ∈ single R s ×ˢ (univ : Finset (R → Bit)) ↔ e p ∈ sample R s := by
    simp [e, single]
  exact ent_equiv e h (XY row)

theorem post_maskEnt :
    mean (single R s) (fun p => maskEnt (liftRow row) (post row s p)) =
      maskEnt row s - maskInfo row s := by
  have h := ent_pair (single R s ×ˢ (univ : Finset (R → Bit)))
    (mask (liftRow row)) (fun p => mask row p.1)
  rw [ent_pair_comm, ent_scene, ent_prod_fst univ_nonempty, cond_prod_fst univ_nonempty] at h
  unfold maskInfo maskEnt post single
  unfold single at h
  linarith

end Local

section Trial

variable [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Mul G] [Fintype C]

theorem newEnt_eq_mean (R C : Type) [Fintype R] [Fintype C] (a : K) (z : S → K → G) :
    newEnt R C a z =
      mean (univ : Finset (World R K S G C))
        (fun w => maskEnt (src a) (prior a z w)) := by
  rw [newEnt, ← univ_product_univ, cond_prod_fst univ_nonempty]
  rfl

theorem bitLog_card_bits (I : Type) [Fintype I] [DecidableEq I] :
    bitLog (Fintype.card (I → Bit)) = (Fintype.card I : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Fintype.card_fun, ZMod.card, bitLog, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ hl.ne']

omit [Fintype K] [Fintype S] [Fintype G] [Mul G] [Fintype C] in
theorem maskEnt_ge_rows (a : K) {s : Finset (World R K S G C)} (hs : s.Nonempty) :
    (Fintype.card R : ℝ) ≤ maskEnt (src a) s := by
  have h : ent (single R s) (fun p => p.2) ≤ maskEnt (src a) s := by
    refine ent_le_of_factors fun p _ q _ he => ?_
    funext r
    simpa only [mask, src_anchor] using congrFun he (r,a)
  have h' : ent (single R s) (fun p => p.2) = (Fintype.card R : ℝ) := by
    have he := ent_prod_snd hs (id : (R → Bit) → (R → Bit)) (t := univ)
    rw [ent_id, card_univ, bitLog_card_bits] at he
    exact he
  exact h' ▸ h

theorem newEnt_ge_rows (R C : Type) [Fintype R] [Fintype C] [Nonempty C]
    [Nonempty S] [Nonempty G] (a : K) (z : S → K → G) :
    (Fintype.card R : ℝ) ≤ newEnt R C a z := by
  rw [newEnt_eq_mean, ← mean_const (univ_nonempty (α := World R K S G C)) (Fintype.card R : ℝ)]
  exact mean_mono fun w hw => maskEnt_ge_rows a ⟨w, cell_mem (obs a z) hw⟩

theorem newEnt_le_slots (R C : Type) [Fintype R] [Fintype C] (a : K) (z : S → K → G) :
    newEnt R C a z ≤ slotCount R K := by
  apply (cond_le_ent _ _ _).trans
  apply (ent_le_bitLog_image _ _).trans
  apply (bitLog_mono (card_le_univ _)).trans
  have hb := bitLog_card_bits (R × K)
  rw [Fintype.card_prod, Nat.cast_mul] at hb
  exact hb.le

theorem rate_nonneg (R : Type) [Fintype R] [Nonempty S] [Nonempty G]
    (a : K) (z : S → K → G) (j : ℕ) : 0 ≤ rate R a z j := by
  unfold rate
  exact div_nonneg (sub_nonneg.mpr (newEnt_ge_rows _ _ _ _)) (by unfold slotCount; positivity)

theorem rate_le_one (R : Type) [Fintype R] [Nonempty R]
    (a : K) (z : S → K → G) (j : ℕ) : rate R a z j ≤ 1 := by
  let _ : Nonempty K := ⟨a⟩
  rw [rate, div_le_iff₀ (slotCount_pos R K), one_mul]
  exact (sub_le_self _ (by positivity)).trans (newEnt_le_slots _ _ _ _)

end Trial
end UniformCount.Trial
