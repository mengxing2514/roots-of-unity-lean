import UniformCount.PredictedDefs
import UniformCount.MeanCellSameSide
import UniformCount.TrialCutDefs
import UniformCount.EntropyLevels

/-! Bounding missed blocks with all normalized rows, permutations, and current
prefixes held fixed. Only the rotations and the next bits are averaged here. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

private theorem disagreements_le {α : Type} [DecidableEq α] (U P Q : Finset α) :
    (U.filter (fun t => decide (t ∈ P) ≠ decide (t ∈ Q))).card ≤
      (P \ Q).card + (Q \ P).card := by
  refine le_trans (card_le_card ?_) (card_union_le (P \ Q) (Q \ P))
  intro t ht
  have hne := (mem_filter.mp ht).2
  by_cases hp : t ∈ P <;> by_cases hq : t ∈ Q <;>
    simp [hp, hq] at hne ⊢

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K]
  [Fintype S] [Fintype G] [Fintype C] [Group G] (a : K) (z : S → K → G)

private def appears (w : World R K S G C) (t : Finset (R × K)) (ω : R → G) : Bool :=
  decide (t ∈ (partition a z (withRotations w ω)).parts)

private theorem missed_subset (w : World R K S G C) (ω : R → G) :
    (partition a z (withRotations w ω)).parts \ predicted a z (withRotations w ω) ⊆
      mixed a z (withRotations w ω) ∪
      ((univ.filter (pureBlock a w)).filter (fun t =>
        appears a z w t ω ≠ majorityBit univ (appears a z w t))) := by
  intro t ht
  obtain ⟨hp, hn⟩ := mem_sdiff.mp ht
  rw [predicted_withRotations] at hn
  by_cases h : pureBlock a w t
  · apply mem_union.mpr
    right
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
    intro he
    apply hn
    exact mem_predicted.mpr ⟨h, he.symm.trans (decide_eq_true hp)⟩
  · apply mem_union.mpr
    left
    refine mem_filter.mpr ⟨hp, ?_⟩
    have hne := (partition a z (withRotations w ω)).nonempty t hp
    by_contra hm
    apply h
    refine ⟨hne, ?_⟩
    intro i hi
    rw [mem_rowSlots, blockRow, dite_eq_left hne]
    by_contra hdiff
    exact hm ⟨i, hi, hne.choose, hne.choose_spec, hdiff⟩

omit [Nonempty R] in
private theorem appears_rotate (w : World R K S G C) (t : Finset (R × K))
    (c : G) (ω : R → G) :
    appears a z w t (fun r => c * ω r) = appears a z w t ω := by
  have h : partition a z (withRotations w (fun r => c * ω r)) =
      partition a z (withRotations w ω) := partition_rotate a z (withRotations w ω) c
  unfold appears
  rw [h]

private def bitEquiv : Bool ≃ Bit :=
  Fintype.equivOfCardEq (by simp [Bit, ZMod.card])

private def bitsEquiv (R : Type) : (R → Bool) ≃ (R → Bit) :=
  Equiv.arrowCongr (Equiv.refl R) bitEquiv

variable {j : ℕ}

private def nextAppears (w : World R K S G (Word j)) (t : Finset (R × K))
    (D : R → Bool) (ω : R → G) : Bool :=
  decide (t ∈ (partition a z (worldSuccEquiv R K S G j
    (withRotations w ω, bitsEquiv R D))).parts)

/-- The new partition on a pure block ignores rotations of rows assigned
the opposite next bit. It may also ignore more rows with unmatched prefixes. -/
private theorem nextAppears_local (w : World R K S G (Word j))
    (t : Finset (R × K)) (ht : pureBlock a w t) (D : R → Bool) (ω ω' : R → G)
    (hω : ∀ i, D i = D (blockRow a w t) → ω i = ω' i) :
    nextAppears a z w t D ω = nextAppears a z w t D ω' := by
  let v := worldSuccEquiv R K S G j (withRotations w ω', bitsEquiv R D)
  have hf (s : R) (hs : v.2 s = v.2 (blockRow a w t)) : ω s = v.1.2.1 s := by
    apply hω
    apply bitEquiv.injective
    have h := (wordSuccEquiv j).symm.injective hs
    exact congrArg Prod.snd h
  have htag (i : R × K) (hi : i ∈ t) : tags a v i = v.2 (blockRow a w t) :=
    congrArg v.2 (pureBlock_src ht hi)
  have he := partition_local a z v ω (blockRow a w t) hf t htag
  change decide (t ∈ (partition a z (withRotations v ω)).parts) =
    decide (t ∈ (partition a z v).parts)
  simp only [he]

/-- Pointwise cost of using the next partition as a predictor of the current one. -/
def adjacentCost (p : World R K S G (Word j) × (R → Bit)) : ℝ :=
  (((partition a z p.1).parts \ (partition a z (worldSuccEquiv R K S G j p)).parts).card : ℝ)
  + ((partition a z (worldSuccEquiv R K S G j p)).parts \ (partition a z p.1).parts).card

/-- Expected number of missed blocks for a fixed realization of the solutions,
column permutations, and already revealed prefixes. -/
theorem missed_rotation_le (w : World R K S G (Word j)) :
    mean univ (fun ω : R → G =>
      (((partition a z (withRotations w ω)).parts \ predicted a z (withRotations w ω)).card : ℝ))
    ≤ mean univ (fun ω : R → G => ((mixed a z (withRotations w ω)).card : ℝ)) +
      4 * mean univ (fun b : R → Bit => mean univ (fun ω : R → G =>
        adjacentCost a z (withRotations w ω, b))) := by
  let U := univ.filter (pureBlock a w)
  let f := appears a z w
  let g := nextAppears a z w
  let err := fun ω : R → G =>
    ((U.filter (fun t => f t ω ≠ majorityBit univ (f t))).card : ℝ)
  let mix := fun ω : R → G => ((mixed a z (withRotations w ω)).card : ℝ)
  have hmaj := majority_sameSide_count_le U (blockRow a w) f g
    (fun t _ => appears_rotate a z w t)
    (fun t ht => nextAppears_local a z w t (mem_filter.mp ht).2)
  calc
    _ ≤ mean univ (fun ω => mix ω + err ω) := by
      apply mean_mono
      intro ω _
      have h := (card_le_card (missed_subset a z w ω)).trans (card_union_le _ _)
      have hc := Nat.cast_le (α := ℝ) |>.mpr h
      rw [Nat.cast_add] at hc
      exact hc
    _ = mean univ mix + mean univ err := mean_add _ _ _
    _ ≤ _ := by
      refine add_le_add le_rfl (hmaj.trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← mean_univ_equiv (bitsEquiv R) (fun b =>
        mean univ (fun ω : R → G => adjacentCost a z (withRotations w ω, b)))]
      apply mean_mono
      intro D _
      apply mean_mono
      intro ω _
      have hd := disagreements_le U (partition a z (withRotations w ω)).parts
        (partition a z (worldSuccEquiv R K S G j (withRotations w ω, bitsEquiv R D))).parts
      have hc := Nat.cast_le (α := ℝ) |>.mpr hd
      rw [Nat.cast_add] at hc
      exact hc

end UniformCount.Trial
