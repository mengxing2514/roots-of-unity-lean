import UniformCount.PartValues

/-!
For fixed block differences, the slots opposite to the representative
contribute a fixed offset and a negative weight.  This keeps a single bit
for every block, including the cut ones.
-/

namespace UniformCount.Parts
noncomputable section
open scoped Classical

variable {ι C : Type} (P : Parts ι)

/-- The colour of a fixed representative, with a default on the empty set. -/
def repColour (x : ι → ZMod 2) (t : Finset ι) : ZMod 2 :=
  if h : t.Nonempty then x h.choose else 0

def repBit (x : ι → ZMod 2) (t : Finset ι) : Bool :=
  decide (repColour x t = 1)

def signedVal (v : ι → ℂ) (x : ι → ZMod 2) (t : Finset ι) : ℂ :=
  ∑ i ∈ t, if x i = repColour x t then v i else -v i

def offset (v : ι → ℂ) (x : ι → ZMod 2) (t : Finset ι) : ℂ :=
  ∑ i ∈ t, if x i = repColour x t then 0 else v i

private theorem two_colours : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem repBit_inj {x y : ι → ZMod 2} {t : Finset ι} (h : repBit x t = repBit y t) :
    repColour x t = repColour y t := by
  rcases two_colours (repColour x t) with hx | hx <;>
    rcases two_colours (repColour y t) with hy | hy <;>
    simp [repBit, hx, hy] at h ⊢

theorem res_at_rep {x y : ι → ZMod 2} (h : P.res x = P.res y)
    {t : Finset ι} (ht : t ∈ P.parts) {i : ι} (hi : i ∈ t) :
    x i - repColour x t = y i - repColour y t := by
  have hn := P.nonempty t ht
  rw [repColour, repColour, dite_eq_left hn, dite_eq_left hn]
  apply (P.res_eq_iff x y).mp h
  rw [P.piece_eq_of_mem ht hi, P.piece_eq_of_mem ht hn.choose_spec]

theorem eq_of_res_rep {x y : ι → ZMod 2} (h : P.res x = P.res y)
    {t : Finset ι} (ht : t ∈ P.parts) {i : ι} (hi : i ∈ t)
    (hb : repBit x t = repBit y t) : x i = y i := by
  have hh := P.res_at_rep h ht hi
  rw [repBit_inj hb] at hh
  exact sub_left_inj.mp hh

theorem signedVal_uncut (v : ι → ℂ) (x : ι → ZMod 2)
    {t : Finset ι} (ht : t ∈ P.parts) (hc : t ∉ P.cut x) :
    signedVal v x t = blockVal v t := by
  refine Finset.sum_congr rfl fun i hi => ite_eq_left ?_
  have hn := P.nonempty t ht
  rw [repColour, dite_eq_left hn]
  exact by_contra fun h => hc (Finset.mem_filter.mpr ⟨ht, i, hi, hn.choose, hn.choose_spec, h⟩)

private theorem slot_identity (a b : ZMod 2) (z : ℂ) :
    (if a = 1 then z else 0) =
      (if a = b then 0 else z) + (if b = 1 then (if a = b then z else -z) else 0) := by
  rcases two_colours a with rfl | rfl <;> rcases two_colours b with rfl | rfl <;> simp

theorem block_identity (v : ι → ℂ) {x y : ι → ZMod 2} (h : P.res x = P.res y)
    {t : Finset ι} (ht : t ∈ P.parts) :
    (∑ i ∈ t, if y i = 1 then v i else 0) =
      offset v x t + if repBit y t then signedVal v x t else 0 := by
  have hslot (i : ι) (hi : i ∈ t) :
      (if y i = 1 then v i else 0) = (if x i = repColour x t then 0 else v i) +
        (if repBit y t then (if x i = repColour x t then v i else -v i) else 0) := by
    have hsame : x i = repColour x t ↔ y i = repColour y t := by
      rw [← sub_eq_zero, P.res_at_rep h ht hi, sub_eq_zero]
    simpa only [hsame, repBit, decide_eq_true_eq] using
      slot_identity (y i) (repColour y t) (v i)
  rw [Finset.sum_congr rfl hslot, Finset.sum_add_distrib]
  by_cases hb : repBit y t = true <;> simp [hb, offset, signedVal]

theorem mem_inNode_iff {u : ι → C} {c : C} {t : Finset ι} :
    t ∈ P.inNode u c ↔ t ∈ P.parts ∧ ∀ i ∈ t, u i = c := Finset.mem_filter

theorem cut_subset (x : ι → ZMod 2) : P.cut x ⊆ P.parts := Finset.filter_subset _ _

theorem node_mem {u : ι → C} (hfit : P.fits u) {t : Finset ι}
    (ht : t ∈ P.parts) {i : ι} (hi : i ∈ t) : t ∈ P.inNode u (u i) := by
  refine Finset.mem_filter.mpr ⟨ht, fun j hj => hfit j i ?_⟩
  rw [P.piece_eq_of_mem ht hj, P.piece_eq_of_mem ht hi]

theorem sum_inNode [Fintype C] {u : ι → C} (hfit : P.fits u) (f : Finset ι → ℝ) :
    ∑ c : C, ∑ t ∈ P.inNode u c, f t = ∑ t ∈ P.parts, f t := by
  simp only [inNode, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨i, hi⟩ := P.nonempty t ht
  rw [Finset.sum_eq_single (u i)]
  · exact ite_eq_left (Finset.mem_filter.mp (P.node_mem hfit ht hi)).2
  · intro c _ hc
    exact ite_eq_right (fun h => hc (h i hi).symm)
  · simp

variable [Fintype ι]

theorem sum_slots_inNode {u : ι → C} (hfit : P.fits u) (c : C) (f : ι → ℂ) :
    ∑ t ∈ P.inNode u c, ∑ i ∈ t, f i = ∑ i : ι, if u i = c then f i else 0 := by
  have hsum (t : Finset ι) :
      ∑ i ∈ t, f i = ∑ i : ι, if i ∈ t then f i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u i = c
  · have hm : P.piece i ∈ P.inNode u c := by
      rw [← h]
      exact P.node_mem hfit (P.piece_mem i) (P.mem_piece i)
    rw [Finset.sum_eq_single (P.piece i), ite_eq_left (P.mem_piece i), ite_eq_left h]
    · intro t ht hne
      exact ite_eq_right fun hi => hne (P.piece_eq_of_mem (P.mem_inNode_iff.mp ht).1 hi).symm
    · exact fun hh => (hh hm).elim
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t ht => ite_eq_right ?_
    exact fun hi => h ((P.mem_inNode_iff.mp ht).2 i hi)

/-- All representative bits in one node have a fixed signed sum. -/
theorem signed_sum_zero {u : ι → C} (hfit : P.fits u) (c : C) (v : ι → ℂ)
    {x y : ι → ZMod 2} (h : P.res x = P.res y)
    (hz : ∑ i ∈ Finset.univ.filter (fun i => u i = c ∧ y i = 1), v i = 0) :
    (∑ t ∈ P.inNode u c, if repBit y t then signedVal v x t else 0) =
      -(∑ t ∈ P.inNode u c, offset v x t) := by
  have he : (∑ t ∈ P.inNode u c, ∑ i ∈ t, if y i = 1 then v i else 0) = 0 := by
    rw [P.sum_slots_inNode hfit c (fun i => if y i = 1 then v i else 0)]
    rw [Finset.sum_filter] at hz
    simpa only [ite_and] using hz
  have hh := Finset.sum_congr (s₁ := P.inNode u c) rfl
    (fun t ht => P.block_identity v h (P.mem_inNode_iff.mp ht).1)
  rw [hh, Finset.sum_add_distrib] at he
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

end
end UniformCount.Parts
