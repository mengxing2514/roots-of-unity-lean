module

public import UnityRelations.RoughFinite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Sparse records are actual finite types: a subset of known positions
and one letter per selected position. No integer coefficient encoding
is identified with an assumed count. -/
namespace Unity.RoughRecords

open Finset Real
open scoped Classical BigOperators
noncomputable section

variable {X A : Type*} [Fintype X] [Fintype A]

def Packet (X A : Type*) [Fintype X] (k : ℕ) :=
  Σ S : {S : Finset X // S.card ≤ k}, ↥S.1 → A

theorem packet_card (k : ℕ) :
    Nat.card (Packet X A k) =
      ∑ j ∈ range (k+1), (Fintype.card X).choose j * (Fintype.card A)^j := by
  let U : Finset (Finset X) := (univ.powerset).filter (fun S : Finset X => S.card ≤ k)
  let e : Packet X A k ≃ (Σ S : U, ↥S.1 → A) :=
    ⟨fun x => ⟨⟨x.1.1,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),x.1.2⟩⟩,x.2⟩,
      fun x => ⟨⟨x.1.1,(mem_filter.mp x.1.2).2⟩,x.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  have H : (∑ S : U, Fintype.card (↥S.1 → A)) = ∑ S ∈ U, (Fintype.card A)^S.card := by
    simp only [Fintype.card_fun,Fintype.card_coe]
    exact sum_coe_sort U (fun (S : Finset X) => (Fintype.card A : ℕ)^S.card)
  rw [H]
  have hb (S : Finset X) (hS : S ∈ U) : S.card ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hS).2)
  rw [← sum_fiberwise_of_maps_to (s := U) (t := range (k+1)) hb]
  apply sum_congr rfl
  intro j hj
  have hE : U.filter (fun S => S.card = j) = (univ : Finset X).powersetCard j := by
    ext T
    simp only [U,mem_filter,mem_powersetCard,mem_powerset]
    have hh := Nat.lt_succ_iff.mp (mem_range.mp hj)
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2 ▸ hh⟩,h.2⟩
  calc
    _ = ∑ S ∈ U with S.card = j, (Fintype.card A)^j := by
      apply sum_congr rfl
      intro S hs
      rw [(mem_filter.mp hs).2]
    _ = _ := by rw [hE,sum_const,nsmul_eq_mul,card_powersetCard,card_univ]; rfl

theorem packet_bound (k : ℕ) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    (Nat.card (Packet X A k) : ℝ) ≤ (1 + (Fintype.card A : ℝ)*z)^(Fintype.card X) / z^k := by
  rw [packet_card,Nat.cast_sum]
  push_cast
  exact RoughFinite.sparse_binomial _ _ (by positivity) hz hz'

theorem packet_bound_exp (k : ℕ) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    (Nat.card (Packet X A k) : ℝ) ≤
      exp ((Fintype.card X : ℝ) * Fintype.card A * z - (k:ℝ)*log z) := by
  refine (packet_bound (X := X) (A := A) k z hz hz').trans ?_
  rw [exp_sub, Real.exp_nat_mul,exp_log hz, mul_assoc, Real.exp_nat_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by
    simpa [add_comm] using Real.add_one_le_exp ((Fintype.card A : ℝ)*z)) _) (by positivity)

end
end Unity.RoughRecords
