module

public import UnityRelations.ProbeBlockWord
public import UnityRelations.ProbeBlockPool

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

open Unity.HeightUpper.Scalar Unity.WeightedField

variable {s m : ℕ} {z : Fin s → ℂ} {c : Fin s → ℤ}

def decode (m : ℕ) (i : Fin s) (b : Packet) : Record s :=
  if b.1 = 0 then (if b.2 = 0 then {(i, 1, 1)} else 0)
  else b.1.map (fun x => (i, b.1.card, suffixAt m b.1.card x.2 * b.2))

def Trial.packet (t : Trial m z c) (i : Fin s) : Packet :=
  if t.a i = i then
    if (t.B i).card = 1 then single
    else ⟨t.word i, suffixAt m (t.B i).card (z i)⟩
  else blank

theorem Trial.fiber (t : Trial m z c) (i : Fin s) :
    (univ.filter (fun j => t.a j = i)) = if t.a i = i then t.B i else ∅ := by
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have hmem : i ∈ t.B j := h ▸ t.anchor j
    have he := (t.a_same j i hmem).trans h
    rw [ite_eq_left he, t.same j i hmem]
    exact t.self j
  · intro h
    split at h
    · rename_i he
      exact (t.a_same i j h).trans he
    · exact (notMem_empty _ h).elim

private theorem one_digit (m : ℕ) (x : ℂ) : suffixAt m 1 x = 1 := by
  funext p
  exact ite_eq_right (fun h : p ∈ m.primeFactors ∧ p ≤ 1 =>
    (Nat.mem_primeFactors.mp h.1).1.one_lt.not_ge h.2)

private theorem digit_mul (m q : ℕ) (x y : ℂ) (hy : y ≠ 0) :
    suffixAt m q (x / y) * suffixAt m q y = suffixAt m q x := by
  funext p
  rw [Pi.mul_apply, suffixAt, suffixAt, suffixAt]
  split
  · rw [← proj_mul, div_mul_cancel₀ _ hy]
  · rw [one_mul]

private theorem sum_entry (t : Trial m z c) (U : Finset (Fin s)) :
    (∑ j ∈ U, ({t.entry j} : Record s)) = U.val.map t.entry := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert j U hj ih =>
    rw [sum_insert hj, ih, insert_val_of_notMem hj, Multiset.map_cons, Multiset.singleton_add]

theorem Trial.decode_packet (t : Trial m z c) (hm : Squarefree m) (hz : ∀ i, z i ^ m = 1)
    (i : Fin s) :
    decode m i (t.packet i) = ∑ j ∈ univ.filter (fun j => t.a j = i), ({t.entry j} : Record s) := by
  rw [sum_entry, t.fiber, Trial.packet]
  by_cases ha : t.a i = i
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases hsz : (t.B i).card = 1
    · rw [ite_eq_left hsz]
      have he : t.B i = {i} := by
        obtain ⟨j,hj⟩ := card_eq_one.mp hsz
        have hij := t.self i
        rw [hj, mem_singleton] at hij
        exact hj.trans (congrArg (fun l : Fin s => ({l} : Finset _)) hij.symm)
      rw [he]
      simp [decode, single, Trial.entry, ha, hsz, one_digit]
    · rw [ite_eq_right hsz]
      have hw : t.word i ≠ 0 := by
        intro h
        have hh := (t.word_card i).symm
        rw [h, Multiset.card_zero] at hh
        exact (card_pos.mpr ⟨i,t.self i⟩).ne' hh
      simp only [decode, hw, ite_false, t.word_card]
      rw [Trial.word, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro j hj
      simp only [Function.comp_apply, Trial.entry, t.a_same i j hj, t.same i j hj, ha,
        digit_mul _ _ _ _ (nonzero hm hz i)]
  · simp [ha, decode, blank]

theorem Trial.decode_all (t : Trial m z c) (hm : Squarefree m) (hz : ∀ i, z i ^ m = 1) :
    (∑ i, decode m i (t.packet i)) = t.record := by
  simp_rw [t.decode_packet hm hz]
  rw [sum_fiberwise, sum_entry]
  rfl

end Unity.ProbeBlock
end
