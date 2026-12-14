import UniformCount.PartEntropyBlocks
import UniformCount.EntropyLevelsLocal
import UniformCount.LocalPFRJoint

/-! For a fixed cut, recover all bits from the bits on one side, the
within-block differences, and one extra bit for each block wholly on the
other side. Applying this in both directions controls the number of cuts. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Parts
open Trial

variable {ι Ω : Type} (P : Parts ι)

/-- Coordinates outside the specified side are padded by zero. -/
def cutView (x : ι → Bit) (b : Bit) (y : ι → Bit) : ι → Bit :=
  fun i => if x i = b then y i else 0

theorem cutView_congr (x : ι → Bit) (b : Bit) {y z : ι → Bit}
    (h : ∀ i, x i = b → y i = z i) : cutView x b y = cutView x b z := by
  funext i
  by_cases hi : x i = b
  · simp [cutView, hi, h i hi]
  · simp [cutView, hi]

private theorem bit_options (b : Bit) : b = 0 ∨ b = 1 :=
  (by decide : ∀ c : Bit, c = 0 ∨ c = 1) b

theorem inNode_card_add_cut (x : ι → Bit) :
    ((P.inNode x 0).card : ℝ) + (P.inNode x 1).card + (P.cut x).card = P.parts.card := by
  unfold inNode cut
  simp_rw [← Finset.sum_boole]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ P.parts, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      by_cases hc : ∃ i ∈ t, ∃ j ∈ t, x i ≠ x j
      · have hn (c : Bit) : ¬ ∀ i ∈ t, x i = c := by
          obtain ⟨i, hi, j, hj, hne⟩ := hc
          exact fun h => hne ((h i hi).trans (h j hj).symm)
        simp [hc, hn 0, hn 1]
      · obtain ⟨i, hi⟩ := P.nonempty t ht
        have he (j) (hj : j ∈ t) : x j = x i :=
          by_contra fun h => hc ⟨j, hj, i, hi, h⟩
        rcases bit_options (x i) with h | h
        · have h0 : ∀ j ∈ t, x j = 0 := fun j hj => (he j hj).trans h
          have h1 : ¬ ∀ j ∈ t, x j = 1 := fun h' => zero_ne_one (h.symm.trans (h' i hi))
          simp [hc, h1]
          exact h0
        · have h1 : ∀ j ∈ t, x j = 1 := fun j hj => (he j hj).trans h
          have h0 : ¬ ∀ j ∈ t, x j = 0 := fun h' => zero_ne_one ((h' i hi).symm.trans h)
          simp [hc, h0]
          exact h1
    _ = _ := by simp

/-- One representative for each block wholly outside the visible side. -/
private def cutRep (x : ι → Bit) (b : Bit) (y : ι → Bit) (t : ↥(P.inNode x b)) : Bit :=
  repColour y t.val

private theorem cut_decode (x : ι → Bit) (b c : Bit) (hbc : ∀ d : Bit, d ≠ b → d = c)
    {y z : ι → Bit} (hv : cutView x c y = cutView x c z) (hr : P.res y = P.res z)
    (hrep : P.cutRep x b y = P.cutRep x b z) : y = z := by
  funext i
  by_cases ht : ∀ j ∈ P.piece i, x j = b
  · have hmem : P.piece i ∈ P.inNode x b := P.mem_inNode_iff.mpr ⟨P.piece_mem i, ht⟩
    have hrp : repColour y (P.piece i) = repColour z (P.piece i) :=
      congrFun hrep ⟨P.piece i, hmem⟩
    have he := P.res_at_rep hr (P.piece_mem i) (P.mem_piece i)
    rw [hrp] at he
    exact sub_left_inj.mp he
  · have hmiss : ∃ j ∈ P.piece i, x j ≠ b := by
      by_contra hn
      exact ht fun j hj => by_contra fun h => hn ⟨j, hj, h⟩
    obtain ⟨j, hj, hne⟩ := hmiss
    have he : y j = z j := by simpa [cutView, hbc _ hne] using congrFun hv j
    have hij := (P.res_eq_iff y z).mp hr i j ((P.mem_piece_iff j i).mp hj).symm
    rw [he] at hij
    exact sub_left_inj.mp hij

private theorem cut_one_side_bound (s : Finset Ω) (x : ι → Bit) (Y : Ω → ι → Bit)
    (b c : Bit) (hbc : ∀ d : Bit, d ≠ b → d = c) :
    ent s Y ≤ ent s (fun w => cutView x c (Y w)) +
        ent s (fun w => P.res (Y w)) + ((P.inNode x b).card : ℝ) := by
  let U := fun w => cutView x c (Y w)
  let V := fun w => P.res (Y w)
  let W := fun w => P.cutRep x b (Y w)
  have hw : ent s W ≤ ((P.inNode x b).card : ℝ) := by
    apply (ent_le_bitLog_image s W).trans
    apply (bitLog_mono (card_le_univ _)).trans
    rw [bitLog_card_bits, Fintype.card_coe]
  calc
    _ ≤ ent s (fun w => ((U w, V w), W w)) := by
      refine ent_le_of_factors fun u _ v _ he => ?_
      simp only [Prod.mk.injEq] at he
      exact P.cut_decode x b c hbc he.1.1 he.1.2 he.2
    _ ≤ ent s (fun w => (U w, V w)) + ent s W :=
      ent_pair_le_add s (fun w => (U w, V w)) W
    _ ≤ _ := add_le_add (ent_pair_le_add s U V) hw

/-- If the two sides are independent, the entropy cost of the two visible
sides together is at most the entropy of the full vector. -/
theorem ent_add_cut_le (s : Finset Ω) (x : ι → Bit) (Y : Ω → ι → Bit)
    (hind : LocalPFR.Independent s (fun w => cutView x 0 (Y w))
                                  (fun w => cutView x 1 (Y w))) :
    ent s Y + ((P.cut x).card : ℝ) ≤
      2 * ent s (fun w => P.res (Y w)) + (P.parts.card : ℝ) := by
  have hsum : ent s (fun w => cutView x 0 (Y w)) +
      ent s (fun w => cutView x 1 (Y w)) ≤ ent s Y := by
    rw [← hind.ent_pair_eq]
    exact ent_le_of_factors fun _ _ _ _ h => by rw [h]
  have h0 := P.cut_one_side_bound s x Y 0 1 (by decide)
  have h1 := P.cut_one_side_bound s x Y 1 0 (by decide)
  linarith only [hsum, h0, h1, P.inNode_card_add_cut x]

end UniformCount.Parts
