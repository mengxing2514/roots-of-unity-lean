module

public import UnityRelations.ProbeBlockPartition

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

open Unity.HeightUpper.Scalar Unity.WeightedField

variable {s m : ℕ} {z : Fin s → ℂ} {c : Fin s → ℤ}

/-- Every submultiset of a mapped finite set comes from a subset. -/
private theorem lift {α : Type} (f : Fin s → α) (v : Multiset α) :
    ∀ A : Finset (Fin s), v ≤ A.val.map f → ∃ T ⊆ A, T.val.map f = v := by
  induction v using Multiset.induction_on with
  | empty => exact fun _ _ => ⟨∅, empty_subset _, by simp⟩
  | cons x v ih =>
    intro A h
    obtain ⟨q, hq⟩ := Multiset.le_iff_exists_add.mp h
    rw [Multiset.cons_add] at hq
    obtain ⟨y, hy, hxy, hrem⟩ := (Multiset.map_eq_cons f A.val (v + q) x).mpr hq
    have hle : v ≤ (A.erase y).val.map f := by
      rw [erase_val, hrem]
      exact Multiset.le_add_right _ _
    obtain ⟨T, hT, he⟩ := ih _ hle
    have hya : y ∉ T := fun hmem => notMem_erase _ _ (hT hmem)
    refine ⟨insert y T, insert_subset_iff.mpr ⟨hy, hT.trans (erase_subset _ _)⟩, ?_⟩
    rw [insert_val_of_notMem hya, Multiset.map_cons, hxy, he]

def Trial.word (t : Trial m z c) (i : Fin s) : Word ℤ :=
  (t.B i).val.map fun j => (c j, z j / z (t.a i))

@[simp] theorem Trial.word_card (t : Trial m z c) (i : Fin s) :
    (t.word i).card = (t.B i).card := by simp [Trial.word]

theorem Trial.word_cost (t : Trial m z c) (i : Fin s) (H : ℕ) :
    cost H (t.word i) = ∑ j ∈ t.B i, depth H (c j) := by
  change ((t.word i).map (fun z => depth H z.1)).sum = _
  rw [Trial.word, Multiset.map_map]
  rfl

theorem Trial.block (t : Trial m z c) (hm : Squarefree m) (hzi : Function.Injective z)
    (hz : ∀ i, z i ^ m = 1) (i : Fin s) (hsz : (t.B i).card ≠ 1) : Block m (t.word i) := by
  have hn := nonzero hm hz (t.a i)
  let f (j : Fin s) := (c j : ℂ) * (z j / z (t.a i))
  have hf : values coeff (t.word i) = (t.B i).val.map f := by
    rw [values, Trial.word, Multiset.map_map]
    rfl
  have he (U : Finset (Fin s)) :
      (U.val.map f).sum = (∑ j ∈ U, (c j : ℂ) * z j) / z (t.a i) := by
    change (∑ j ∈ U, (c j : ℂ) * (z j / z (t.a i))) = _
    simp only [sum_div, mul_div_assoc]
  refine ⟨?_, ?_, ⟨c (t.a i), ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    simp only [div_pow, hz, div_one]
  · rw [Distinct, Trial.word, Multiset.map_map]
    refine (t.B i).nodup.map ?_
    intro j k h
    change z j / z (t.a i) = z k / z (t.a i) at h
    exact hzi (by simpa only [div_mul_cancel₀ _ hn] using congrArg (fun x => x * z (t.a i)) h)
  · exact Multiset.mem_map.mpr ⟨t.a i, t.anchor i, by simp [div_self hn]⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hx
    change c j ≠ 0
    intro h
    have he' : ({j} : Finset (Fin s)) ≠ t.B i := by
      intro h'
      exact hsz (by rw [← h', card_singleton])
    exact t.minimal i {j} (singleton_subset_iff.mpr hj) (singleton_nonempty j) he'
      (by simp [h])
  · rw [hf, he, t.zero, zero_div]
  · intro u hu hne v hv hvne hsum
    have hv' : v ≤ (t.B i).val.map f := by
      rw [← hf]
      exact hv.trans (Multiset.map_le_map hu)
    obtain ⟨T,ht,hvt⟩ := lift f v _ hv'
    have htn : T.Nonempty := by
      by_contra ht'
      exact hvne (by rw [← hvt, not_nonempty_iff_eq_empty.mp ht']; simp)
    have hneq : T ≠ t.B i := by
      intro ht'
      have hle := Multiset.card_le_card hv
      rw [← hvt, ht', Multiset.card_map, values, Multiset.card_map] at hle
      exact hne (Multiset.eq_of_le_of_card_le hu (by rw [t.word_card]; exact hle))
    rw [← hvt, he] at hsum
    exact div_ne_zero (t.minimal i T ht htn hneq) hn hsum

end Unity.ProbeBlock
end
