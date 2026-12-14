import UniformCount.TrialCutEntropy
import UniformCount.EntropyLevelsStep
import UniformCount.TrialSwapMean

/-! Apply the cut inequality to the two successive mask experiments. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial
open LocalPFR Parts

variable {Ω Γ α β ι R K S G : Type}

private theorem mean_via_equiv {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (hm : ∀ u, u ∈ s ↔ e u ∈ t) (f : Γ → ℝ) :
    mean s (fun u => f (e u)) = mean t f := by
  have hcard : s.card = t.card := Finset.card_bij' (fun u _ => e u) (fun v _ => e.symm v)
    (fun u => (hm u).mp) (fun v hv => (hm _).mpr (by simpa using hv))
    (fun u _ => e.symm_apply_apply u) (fun v _ => e.apply_symm_apply v)
  unfold mean
  rw [hcard, Finset.sum_equiv e (g := f) hm (fun _ _ => rfl)]

private theorem independent_via_equiv {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (hm : ∀ u, u ∈ s ↔ e u ∈ t) (x : Γ → α) (y : Γ → β)
    (h : Independent t x y) :
    Independent s (fun u => x (e u)) (fun u => y (e u)) := by
  intro F H
  apply (mean_via_equiv e hm (fun v => F (x v) * H (y v))).trans
  exact (h F H).trans (congrArg₂ (· * ·) (mean_via_equiv e hm (fun v => F (x v)))
    (mean_via_equiv e hm (fun v => H (y v)))).symm

variable [Fintype R]

/-- The entropy of any statistic of the second mask can only decrease when
the first mask is given. Both masks have the same unconditional law. -/
theorem post_observation_le (row : Ω → ι → R) (s : Finset Ω) (f : (ι → Bit) → α) :
    mean (single R s) (fun p =>
      ent (single R (post row s p)) (fun q => f (mask (liftRow row) q))) ≤
      ent (single R s) (fun p => f (mask row p)) := by
  let e := Equiv.prodAssoc Ω (R → Bit) (R → Bit)
  have he : ∀ p, p ∈ single R s ×ˢ (univ : Finset (R → Bit)) ↔ e p ∈ sample R s := by
    intro p
    simp [e, single]
  have hc := cond_prod_fst (s := single R s) (univ_nonempty (α := R → Bit))
    (mask row) (fun q => f (mask (liftRow row) q))
  refine hc.ge.trans ((cond_le_ent _ _ _).trans ?_)
  exact ((ent_equiv e he (fun w => f (Y row w))).trans
    ((ent_Y row s f).trans (ent_X_single row s f))).le

/-- The conditional independence hypothesis is required only for first
masks in the support of the experiment. -/
theorem mean_cut_of_independent (row : Ω → ι → R) {s : Finset Ω} (hs : s.Nonempty)
    (P : Parts ι)
    (hind : ∀ p ∈ single R s, Independent (single R (post row s p))
      (fun q => cutView (mask row p) 0 (mask (liftRow row) q))
      (fun q => cutView (mask row p) 1 (mask (liftRow row) q))) :
    mean (single R s) (fun p => ((P.cut (mask row p)).card : ℝ)) ≤
      (P.parts.card : ℝ) - maskEnt row s +
        2 * ent (single R s) (fun p => P.res (mask row p)) + maskInfo row s := by
  have hm : mean (single R s) (fun p =>
      maskEnt (liftRow row) (post row s p) + ((P.cut (mask row p)).card : ℝ)) ≤
      mean (single R s) (fun p =>
        2 * ent (single R (post row s p)) (fun q => P.res (mask (liftRow row) q)) +
        (P.parts.card : ℝ)) := by
    exact mean_mono fun p hp => P.ent_add_cut_le _ _ _ (hind p hp)
  have hne : (single R s).Nonempty := hs.product univ_nonempty
  rw [mean_add, mean_add, mean_const_mul, mean_const hne, post_maskEnt] at hm
  linarith only [hm, post_observation_le row s P.res]

variable [Fintype K] [Fintype S] [Fintype G] [Mul G]

/-- Observing the first mask puts its two sides into disjoint sets of new
prefixes. Exchange therefore applies to the second mask in that posterior. -/
theorem post_cut_independent (a : K) (z : S → K → G) (j : ℕ)
    (p : BitDraw R K S G (Word j)) :
    Independent (single R (post (src a) (prior a z p.1) p))
      (fun q => cutView (next a p) 0 (mask (liftRow (src a)) q))
      (fun q => cutView (next a p) 1 (mask (liftRow (src a)) q)) := by
  let e := worldSuccEquiv R K S G j
  let V := e p
  have he : ∀ q, q ∈ post (src a) (prior a z p.1) p ↔ e q ∈ prior a z V :=
    prior_succ_mem_iff a z j p
  have hlast (i : R × K) : (wordSuccEquiv j (tags a V i)).2 = next a p i := by
    change (wordSuccEquiv j ((wordSuccEquiv j).symm (tags a p.1 i, next a p i))).2 = _
    rw [Equiv.apply_symm_apply]
  refine independent_via_equiv _ (single_membership_equiv e he)
    (fun q => cutView (next a p) 0 (next a q))
    (fun q => cutView (next a p) 1 (next a q)) ?_
  intro F H
  apply mean_next_independent a z V (fun c => (wordSuccEquiv j c).2 = 0)
    (fun y => F (cutView (next a p) 0 y)) (fun y => H (cutView (next a p) 1 y))
  · intro y y' hy
    exact congrArg F (cutView_congr _ _ fun i hi => hy i ((hlast i).trans hi))
  · intro y y' hy
    refine congrArg H (cutView_congr _ _ fun i hi => hy i ?_)
    rw [hlast, hi]
    exact one_ne_zero

theorem posterior_cut_bound (a : K) (z : S → K → G) (j : ℕ)
    (w : World R K S G (Word j)) (P : Parts (R × K)) :
    mean (posterior a z w) (fun p => ((P.cut (next a p)).card : ℝ)) ≤
      (P.parts.card : ℝ) - maskEnt (src a) (prior a z w) +
        2 * ent (posterior a z w) (fun p => P.res (next a p)) +
        maskInfo (src a) (prior a z w) := by
  have hs : (prior a z w).Nonempty := cell_nonempty (obs a z) (mem_univ w)
  refine mean_cut_of_independent (src a) hs P ?_
  intro p hp
  have hp1 : p.1 ∈ prior a z w := (mem_single (prior a z w) p).mp hp
  have he : prior a z p.1 = prior a z w := cell_eq_of_mem (s := univ) (x := obs a z) hp1
  rw [← he]
  exact post_cut_independent a z j p

end UniformCount.Trial
