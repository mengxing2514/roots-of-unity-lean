import UniformCount.TrialDecodeRecovery

/-!
Recovery of every slot. A block outside the predicted family receives a
representative bit. A zero common block is a full row by minimality and has
a visible anchor slot. Nonzero common blocks use sequential prediction.
-/

namespace UniformCount.Trial

open Finset
open scoped Classical

noncomputable section

variable {R K S G C : Type} [Nonempty R] [Fintype R] [Fintype K]
  [Fintype S] [Fintype G] [Fintype C] [Group G]
  (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

local notation "Draw" => World R K S G C × (R → Bit)

variable {u v : World R K S G C × (R → Bit)}

def zeroBits (p : Draw) (i : Fin (Fintype.card R)) : Bool :=
  bColor p.2 ((Fintype.equivFin R).symm i)

def repBits (p : Draw) (i : R × K) : Bool := decide (next a p i = 1)

omit [Nonempty R] in
private theorem transfer_bit (ho : obs a z u.1 = obs a z v.1)
    (hq : (partition a z u.1).res (next a u) = (partition a z v.1).res (next a v))
    {t : Finset (R × K)} (ht : t ∈ (partition a z u.1).parts)
    {i j : R × K} (hi : i ∈ t) (hj : j ∈ t) (he : next a u j = next a v j) :
    next a u i = next a v i := by
  rw [← partition_congr a z ho] at hq
  have hd := ((partition a z u.1).res_eq_iff _ _).mp hq i j
    (((partition a z u.1).piece_eq_of_mem ht hi).trans
      ((partition a z u.1).piece_eq_of_mem ht hj).symm)
  rw [he] at hd
  exact sub_left_inj.mp hd

private theorem next_eq_of_zero (hz : ∀ s, ValidRow acoef (ρ ∘ z s))
    (ho : obs a z u.1 = obs a z v.1)
    (hq : (partition a z u.1).res (next a u) = (partition a z v.1).res (next a v))
    (he : zeroBits u = zeroBits v) {t : Finset (R × K)} (ht : t ∈ (partition a z u.1).parts)
    (hp : t ∈ predicted a z u.1) (hzero : blockVal (slotWeight a z ρ acoef u.1) t = 0)
    {i : R × K} (hi : i ∈ t) : next a u i = next a v i := by
  let r := blockRow a u.1 t
  have full : t = rowSlots a u.1 r := by
    have sub := predicted_pure hp
    refine Finset.Subset.antisymm sub.2 ?_
    by_contra hn
    exact (rowSlots_minimal a z ρ acoef hz u.1 r).2 t sub.1 ⟨sub.2, hn⟩ hzero
  have anchor : (r, a) ∈ t := by
    rw [full]
    exact mem_rowSlots.mpr (src_anchor a u.1 r)
  apply transfer_bit a z ho hq ht hi anchor
  have eq := congrFun he (Fintype.equivFin R r)
  simp only [zeroBits, Equiv.symm_apply_apply] at eq
  change u.2 (src a u.1 (r, a)) = v.2 (src a v.1 (r, a))
  rw [src_anchor, src_anchor]
  exact eq_bit_of_decide eq

/-- The two masks, the observed data, the residue and the paid bits
    determine the entire next slot vector. -/
theorem slot_decodes (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) :
    Tally.Decodes (univ : Finset Draw) (next a) (fun p => obs a z p.1)
      (fun p => (partition a z p.1).res (next a p)) (missedMask a z)
      (wrongMask a z ρ acoef) zeroBits (repBits a) := by
  intro p _ q _ ho hq hx hy he hrep
  funext i
  let t := (partition a z p.1).piece i
  have ht : t ∈ (partition a z p.1).parts := (partition a z p.1).piece_mem i
  have hi : i ∈ t := (partition a z p.1).mem_piece i
  by_cases hp : t ∈ predicted a z p.1
  · by_cases hzero : blockVal (slotWeight a z ρ acoef p.1) t = 0
    · exact next_eq_of_zero a z ρ acoef hz ho hq he ht hp hzero hi
    · exact next_eq_of_nonzero a z ρ acoef ho hx hy ht hp hzero hi
  · have flag := (missedMask_reads a z p ht).mpr hp
    have hr := hrep _ flag
    exact transfer_bit a z ho hq ht hi
      (BlockMask.slot_mem (defaultSlot R a) ((partition a z p.1).nonempty _ ht))
      (eq_bit_of_decide hr)

/-- The conditional entropy cost of the actual two slot masks. -/
theorem slot_entropy_bound (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) :
    newEnt R C a z ≤ (Fintype.card R : ℝ) +
      cond univ (fun p : Draw => (partition a z p.1).res (next a p)) (fun p => obs a z p.1) +
      mean univ (fun p : Draw => (((partition a z p.1).parts \ predicted a z p.1).card : ℝ)) +
      cond (univ : Finset Draw) (missedMask a z) (fun p => obs a z p.1) +
      cond (univ : Finset Draw) (wrongMask a z ρ acoef) (fun p => obs a z p.1) := by
  rcases (univ : Finset Draw).eq_empty_or_nonempty with hempty | hs
  · simp [newEnt, hempty]
  have hdec := slot_decodes (R := R) (C := C) a z ρ acoef hz
  apply (Tally.decoder_bound hs hdec).trans
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mean_mono (fun p _ => missedMask_ones a z p))) le_rfl) le_rfl

end
end UniformCount.Trial
