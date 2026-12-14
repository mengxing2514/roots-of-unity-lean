module

public import UnityRelations.LeafHeavySplit
public import UnityRelations.LeafHeavyPool

/-! The large multiplicities and the corresponding signed totals fit in the pool. -/

@[expose] public section
noncomputable section
namespace Unity.LeafHeavy
open Unity.MiddleScan Finset Real
open scoped Classical

variable {ι : Type*} [Fintype ι] {P d H m : ℕ} {L : ι → Row}

theorem record_mem (hd : 0 < d) (hp : H ≤ P) (h : Valid d H m L) :
    R P L ∈ pool ι P d m := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, record_mass h P⟩
  rintro ⟨i, x, k, b⟩ he
  have hkm : k ≤ m := (Finset.single_le_sum (f := fun e : Entry ι => e.2.2.1)
    (fun _ _ => Nat.zero_le _) he).trans (record_mass h P)
  obtain ⟨hx, hk, hb⟩ := mem_record.mp he
  have hlarge : P ^ 2 < k := (heavy_count P L i x hx).1.trans_eq hk
  have hpk : P ≤ k := (Nat.le_self_pow (by decide : 2 ≠ 0) P).trans hlarge.le
  have hroot : x ^ d = 1 := by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (mult_pos.mp hx)
    exact h.root i z (Multiset.mem_of_le (heavy_le P L i) hz)
  have hcoeff : b.natAbs ≤ k ^ 2 := by
    rw [← hb, pow_two]
    have hH : ∀ z ∈ heavy P L i, z.2.natAbs ≤ H :=
      fun z hz => (h.coeff i z (Multiset.mem_of_le (heavy_le P L i) hz)).2
    exact (coeff_bound x hH).trans (Nat.mul_le_mul (hp.trans hpk) hk.le)
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), hlarge⟩, mem_bin hd i x b hroot hcoeff⟩

theorem record_family (hd : 0 < d) (hlog : log (d : ℝ) ≤ log 4 * P)
    (hp : H ≤ P) (hι : Fintype.card ι ≤ m) (F : Finset (Finset (Entry ι)))
    (hf : ∀ S ∈ F, ∃ L : ι → Row, Valid d H m L ∧ R P L = S) :
    (F.card : ℝ) ≤ (64 * exp 2) ^ m := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (pool_card hd hlog hι)
  intro S hs
  obtain ⟨L, h, rfl⟩ := hf S hs
  exact record_mem hd hp h

theorem record_bound [DecidableEq (Finset (Entry ι))] (hd : 0 < d)
    (hlog : log (d : ℝ) ≤ log 4 * P) (hp : H ≤ P) (hι : Fintype.card ι ≤ m)
    (A : Finset (ι → Row)) (ha : ∀ L ∈ A, Valid d H m L) :
    ((A.image (R P)).card : ℝ) ≤ (64 * exp 2) ^ m := by
  apply record_family hd hlog hp hι
  intro S hs
  obtain ⟨L, hL, rfl⟩ := mem_image.mp hs
  exact ⟨L, ha L hL, rfl⟩

end Unity.LeafHeavy
end
