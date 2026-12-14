module

public import UnityRelations.ProbeBlockDecode
public import UnityRelations.ProbeBlockMatching

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

open Unity.HeightUpper.Scalar Unity.WeightedField

variable {s m H n Y : ℕ} {z : Fin s → ℂ} {c : Fin s → ℤ}

theorem Trial.expense_le (t : Trial m z c) (H : ℕ) :
    (∑ i, expense H (t.packet i)) ≤ ∑ i, depth H (c i) := by
  rw [← sum_fiberwise univ t.a (fun i => depth H (c i))]
  apply sum_le_sum
  intro i _
  rw [t.fiber, Trial.packet]
  by_cases ha : t.a i = i
  · rw [ite_eq_left ha, ite_eq_left ha]
    split
    · simp [expense, single]
    · rw [expense, t.word_cost]
  · simp [ha, expense, blank]

theorem Trial.mem_assignments (t : Trial m z c) (hm : Squarefree m) (hzi : Function.Injective z)
    (hz : ∀ i, z i ^ m = 1) (hn : (∑ i, depth H (c i)) ≤ n)
    (hy : ∀ p ∈ m.primeFactors, Y ≤ p) (hf : (Arrays H n Y).Finite) :
    t.packet ∈ assignments s H n hf.toFinset := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, (t.expense_le H).trans hn⟩
  intro i
  rw [Trial.packet]
  split
  · split
    · simp [pool]
    · rename_i hsz
      refine mem_insert_of_mem (mem_insert_of_mem (mem_sigma.mpr ⟨?_, ?_⟩))
      · refine hf.mem_toFinset.mpr ⟨m, ⟨Nat.pos_of_ne_zero hm.ne_zero, ?_⟩, t.block hm hzi hz i hsz, ?_⟩
        · exact fun p hp hd => hy p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne_zero⟩)
        · rw [t.word_cost]
          exact (sum_le_sum_of_subset (subset_univ _)).trans hn
      · rw [t.word_card]
        exact mem_anchors hm (hz i) _
  · simp [pool]

theorem compressed : ∃ C : ℕ, 1 ≤ C ∧ Compressed C := by
  obtain ⟨C,hC,hw,hb⟩ := Unity.HeightUpper.Scalar.scalar
  refine ⟨12*C, by omega, ?_⟩
  intro m H n s hm hy hH
  let Y := (C*H)^C
  have hy' (p : ℕ) (hp : p ∈ m.primeFactors) : Y ≤ p := by
    have hle : C ≤ 12*C := by omega
    exact ((Nat.pow_le_pow_right (by positivity : 0 < C*H) hle).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right H hle) (12*C))).trans (hy p hp)
  by_cases hs : s ≤ n
  · have hf : (Arrays H n Y).Finite := (hb H n Y hH le_rfl).1
    let W := hf.toFinset
    have hW : ∑ w ∈ W, (C : ℝ)⁻¹ ^ cost H w ≤ 1 := by
      apply hw H Y hH le_rfl W
      intro w h
      obtain ⟨d,hd,hblock,_⟩ := hf.mem_toFinset.mp h
      exact ⟨d,hd,hblock⟩
    refine ⟨(assignments s H n W).image (fun f => ∑ i, decode m i (f i)),
      card_image_le.trans (card_assignments hC hs W hW), ?_⟩
    intro z c hzi hz hsum hn
    obtain ⟨t⟩ := exists_trial hm hz hsum
    exact ⟨t, mem_image.mpr ⟨t.packet, t.mem_assignments hm hzi hz hn hy' hf, t.decode_all hm hz⟩⟩
  · refine ⟨∅, by simp, ?_⟩
    intro _ c _ _ _ hn
    have he : (∑ _i : Fin s, 1) ≤ ∑ i, depth H (c i) := sum_le_sum fun _ _ => depth_pos _ _
    exact (hs (by simpa using he.trans hn)).elim

end Unity.ProbeBlock
end
