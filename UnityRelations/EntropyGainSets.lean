module

public import UnityRelations.EntropyGainConcentration

/-! A large set with few differences, via common neighbours. The bounds
are finite with no asymptotic or uniformity hypotheses. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical Pointwise

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {W : Finset G} {p : G → ℝ}

omit [AddCommGroup G] [DecidableEq G] in
/-- Any event of mass at least one half contains enough points if none
of its atoms is too large. -/
theorem card_of_small_atoms {S : Finset G} {L : ℝ}
    (hm : 1/2 ≤ ∑ x ∈ S, p x) (ha : ∀ x ∈ S, p x ≤ Real.exp (-L) / 2) :
    Real.exp L ≤ (S.card : ℝ) := by
  have ht : 1/2 ≤ (S.card : ℝ) * (Real.exp (-L) / 2) := by
    simpa using hm.trans (sum_le_sum ha)
  rw [Real.exp_neg, ← mul_div_assoc, ← div_eq_mul_inv] at ht
  have hh : 1 ≤ S.card / Real.exp L := by linarith
  simpa using (le_div_iff₀ (Real.exp_pos L)).mp hh

/-- Sum the sizes of the fibres in T² over the differences that occur in A. -/
private theorem difference_count {A T : Finset G} {L U : ℝ}
    (ha : Real.exp L ≤ (A.card : ℝ)) (ht : (T.card : ℝ) ≤ Real.exp U)
    (hw : ∀ x ∈ A, ∀ y ∈ A, ∃ B : Finset G, Real.exp L ≤ (B.card : ℝ) ∧
      ∀ z ∈ B, x - z ∈ T ∧ y - z ∈ T) :
    ((A - A).card : ℝ) ≤ Real.exp (2 * (U - L)) * A.card := by
  let d (t : G × G) := t.1 - t.2
  have fibres (a) (h : a ∈ A - A) :
      Real.exp L ≤ ∑ t ∈ (T ×ˢ T).filter (fun t => d t = a), (1 : ℝ) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp h
    obtain ⟨B, hB, hT⟩ := hw x hx y hy
    simp only [sum_const, nsmul_eq_mul, mul_one]
    refine hB.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun z => (x-z,y-z)) ?_ ?_))
    · intro z hz
      exact mem_filter.mpr ⟨mem_product.mpr (hT z hz), by simp [d]⟩
    · intro z _ z' _ hzz
      exact sub_right_inj.mp (congrArg Prod.fst hzz)
  have counted : ((A - A).card : ℝ) * Real.exp L ≤ (T.card : ℝ)^2 := by
    have hsum := sum_le_sum fibres
    rw [sum_fiberwise_eq_sum_filter, sum_const, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    calc
      _ ≤ ∑ _ ∈ T ×ˢ T, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by norm_num)
      _ = _ := by simp [card_product, pow_two]
  apply le_of_mul_le_mul_right _ (Real.exp_pos L)
  calc
    _ ≤ (T.card : ℝ)^2 := counted
    _ ≤ (Real.exp U)^2 := pow_le_pow_left₀ (by positivity) ht 2
    _ = Real.exp (2 * (U - L)) * Real.exp L * Real.exp L := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
      (Real.exp_pos _).le

/-- Discard the rows with more than one quarter bad partners. Two retained
rows have at least half the original mass in common good partners. -/
theorem Law.small_difference_set (h : Law W p) (P : G → Prop) (T : Finset G) (L U : ℝ)
    (good : loss W p P ≤ 2/100)
    (diff : loss (W ×ˢ W) (fun a => p a.1 * p a.2) (fun a => a.1 - a.2 ∈ T) ≤ 1/100)
    (small : ∀ x ∈ W, P x → p x ≤ Real.exp (-L) / 2)
    (size : (T.card : ℝ) ≤ Real.exp U) :
    ∃ A : Finset G, (∀ a ∈ A, a ∈ W ∧ P a) ∧ Real.exp L ≤ (A.card : ℝ) ∧
      ((A - A).card : ℝ) ≤ Real.exp (2 * (U - L)) * A.card := by
  let row (x z : G) := P z ∧ x - z ∈ T
  let miss (x : G) := loss W p (row x)
  have average : mean W p miss ≤ 3/100 := by
    have second : loss (W ×ˢ W) (fun a => p a.1 * p a.2) (fun a => P a.2) =
        loss W p P :=
      (product_loss W p (fun _ z => P z)).trans (h.mean_const _)
    have hh := (h.prod h).loss_and (fun a => P a.2) (fun a => a.1 - a.2 ∈ T)
    rw [second] at hh
    refine (product_loss W p row).symm.le.trans (hh.trans ?_)
    linarith only [diff, good]
  let retained x := P x ∧ miss x ≤ 1/4
  let A := W.filter retained
  have hA (x) (hx : x ∈ A) : x ∈ W ∧ P x ∧ miss x ≤ 1/4 := mem_filter.mp hx
  have large : Real.exp L ≤ (A.card : ℝ) := by
    refine card_of_small_atoms (p := p) ?_ (fun x hx => small x (hA x hx).1 (hA x hx).2.1)
    have hu : loss W p retained ≤ 2/100 + 4 * (3/100) :=
      (h.loss_and _ _).trans (add_le_add good
        ((h.loss_quarter miss (fun x _ => h.loss_nonneg _)).trans
          (mul_le_mul_of_nonneg_left average (by norm_num))))
    have he := h.filter_loss retained
    change 1/2 ≤ ∑ x ∈ W.filter retained, p x
    linarith
  refine ⟨A, fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩, large,
    difference_count large size ?_⟩
  intro x hx y hy
  let both z := row x z ∧ row y z
  let B := W.filter both
  have hb (z) (hz : z ∈ B) : z ∈ W ∧ row x z ∧ row y z := mem_filter.mp hz
  refine ⟨B, card_of_small_atoms (p := p) ?_
    (fun z hz => small z (hb z hz).1 (hb z hz).2.1.1),
    fun z hz => ⟨(hb z hz).2.1.2, (hb z hz).2.2.2⟩⟩
  have hu : loss W p both ≤ 1/4 + 1/4 :=
    (h.loss_and _ _).trans (add_le_add (hA x hx).2.2 (hA y hy).2.2)
  have he := h.filter_loss both
  change 1/2 ≤ ∑ z ∈ W.filter both, p z
  linarith

end Unity.EntropyGain
