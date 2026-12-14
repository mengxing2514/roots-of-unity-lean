import UniformCount.EntropyLevelsLocal

/-! Successive conditional laws and the exact mutual information identity. -/
noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial
open LocalPFR

variable {Ω Γ α ι R K S G : Type}

theorem doubling_equiv {s : Finset Ω} {t : Finset Γ} [Add α] (e : Ω ≃ Γ)
    (h : ∀ w, w ∈ s ↔ e w ∈ t) (x : Γ → α) :
    doubling s (fun w => x (e w)) = doubling t x := by
  unfold doubling
  rw [ent_equiv e h]
  have he : ∀ w, w ∈ s ×ˢ s ↔ (e.prodCongr e) w ∈ t ×ˢ t := by
    intro w
    simp only [mem_product, Equiv.prodCongr_apply, h]
    rfl
  rw [← ent_equiv (e.prodCongr e) he (fun p => x p.1 + x p.2)]
  rfl

theorem single_membership_equiv [Fintype R] {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (h : ∀ w, w ∈ s ↔ e w ∈ t) (p : Draw Ω R) :
    p ∈ single R s ↔ (e.prodCongr (Equiv.refl _)) p ∈ single R t := by
  simp only [single, mem_product, mem_univ, and_true, Equiv.prodCongr_apply, h]
  rfl

theorem maskEnt_equiv [Fintype R] {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (h : ∀ w, w ∈ s ↔ e w ∈ t) (row : Γ → ι → R) :
    maskEnt (fun w => row (e w)) s = maskEnt row t :=
  ent_equiv _ (single_membership_equiv e h) (mask row)

theorem maskGrowth_equiv [Fintype R] {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (h : ∀ w, w ∈ s ↔ e w ∈ t) (row : Γ → ι → R) :
    maskGrowth (fun w => row (e w)) s = maskGrowth row t :=
  doubling_equiv _ (single_membership_equiv e h) (mask row)

variable [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Mul G]

theorem prior_succ_mem_iff (a : K) (z : S → K → G) (j : ℕ)
    (p q : World R K S G (Word j) × (R → Bit)) :
    q ∈ post (src a) (prior a z p.1) p ↔
      worldSuccEquiv R K S G j q ∈ prior a z (worldSuccEquiv R K S G j p) := by
  simp only [post, prior, mem_cell, single, mem_product, mem_univ, true_and,
    and_true, obs_succ_iff, Prod.mk.injEq]
  rw [and_comm]
  rfl

/-- Moving a posterior statistic from the next level to the two draws at
the current level.  Only invariance under the indicated bijection is used. -/
theorem mean_next_prior (a : K) (z : S → K → G) (j : ℕ)
    (f : Finset (World R K S G (Word j) × (R → Bit)) → ℝ)
    (g : Finset (World R K S G (Word (j+1))) → ℝ)
    (h : ∀ s t, (∀ q, q ∈ s ↔ worldSuccEquiv R K S G j q ∈ t) → f s = g t) :
    mean univ (fun w => g (prior a z w)) =
      mean univ (fun w => mean (single R (prior a z w))
        (fun p => f (post (src a) (prior a z w) p))) := by
  rw [← mean_univ_equiv (worldSuccEquiv R K S G j) (fun w => g (prior a z w))]
  have hm := mean_over_cells_prod (univ : Finset (World R K S G (Word j)))
    (univ : Finset (R → Bit)) (obs a z) (fun t p => f (post (src a) t p))
  rw [univ_product_univ] at hm
  refine Eq.trans ?_ hm.symm
  exact mean_congr fun p _ => (h _ _ (prior_succ_mem_iff a z j p)).symm

def levelInfo (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  mean (univ : Finset (World R K S G (Word j))) (fun w => maskInfo (src a) (prior a z w))

def levelGrowth (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  mean (univ : Finset (World R K S G (Word j))) (fun w => maskGrowth (src a) (prior a z w))

def levelK (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  mean (univ : Finset (World R K S G (Word j))) (fun w => LocalPFR.K (src a) (prior a z w))

theorem levelK_eq (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    levelK R a z j = levelGrowth R a z j + levelInfo R a z j := by
  simp only [levelK, localK_eq, mean_add, levelGrowth, levelInfo]

theorem levelInfo_nonneg (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    0 ≤ levelInfo R a z j :=
  mean_nonneg fun _ _ => maskInfo_nonneg _ _

theorem newEnt_succ (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    newEnt R (Word (j+1)) a z = newEnt R (Word j) a z - levelInfo R a z j := by
  rw [newEnt_eq_mean, mean_next_prior a z j (maskEnt (liftRow (src a))) (maskEnt (src a))
    (fun _ _ h => maskEnt_equiv _ h (src a))]
  simp only [post_maskEnt, mean_sub, newEnt_eq_mean, levelInfo]

theorem rate_drop (R : Type) [Fintype R] [Nonempty R] (a : K) (z : S → K → G) (j : ℕ) :
    slotCount R K * (rate R a z j - rate R a z (j+1)) = levelInfo R a z j := by
  have h := newEnt_succ R a z j
  rw [newEnt_eq_rate, newEnt_eq_rate] at h
  linarith

theorem rate_antitone (R : Type) [Fintype R] [Nonempty R] (a : K) (z : S → K → G) :
    Antitone (rate R a z) := by
  let _ : Nonempty K := ⟨a⟩
  apply antitone_nat_of_succ_le
  intro j
  have h := levelInfo_nonneg R a z j
  rw [← rate_drop R a z j] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (slotCount_pos R K))

end UniformCount.Trial
