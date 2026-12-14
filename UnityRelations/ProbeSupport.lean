module

public import UnityRelations.ProbeSupportDefs
public import UnityRelations.ProbeOrder
public import UnityRelations.ProbeCoeffs
public import UnityRelations.ProbeBlock
public import UnityRelations.ProbeMap
public import UnityRelations.ProbeScale

/-!
## Minimal tensor relations on the high primes

The scalar test is fixed for the entire family. For each object its
coefficients supply a distribution on records. Two independent records
and the linear amount of gap information suffice for the support bound.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeSupport
open Finset Unity.ProbeOrder Unity.ProbeBlock Unity.HeightUpper.Harmonic
open scoped Classical

variable {m d H n s K C : ℕ} {Ω : Type} [Fintype Ω]

private def Projected (Ω : Type) [Fintype Ω] (K n : ℕ) (z : Fin s → ℂ) : Prop :=
  ∃ c : Ω → Fin s → ℤ, (∀ ω, (∑ i, (c ω i : ℂ) * z i) = 0) ∧
    (∀ ω, (∑ i, depth K (c ω i)) ≤ n) ∧
    ∀ I : Finset (Fin s), I.Nonempty → I ≠ univ →
      Fintype.card Ω ≤ 4 * (univ.filter (fun ω => (∑ i ∈ I, (c ω i : ℂ) * z i) ≠ 0)).card

private theorem one_size [Nonempty Ω] (hm : Squarefree m) (hK : 1 ≤ K)
    (hc : Compressed C) (hp : ∀ p ∈ m.primeFactors, (C * K)^C ≤ p)
    (ht : ∀ z : Fin s → ℂ, Function.Injective z → Valid m d H n (univ.image z) →
       Projected Ω K n z)
    (W : Finset (Finset ℂ)) (hw : ∀ S ∈ W, Valid m d H n S)
    (hs : ∀ S ∈ W, S.card = s) (hsn : s ≤ n) :
    W.card ≤ ((32 * C ^ 2) ^ 16) ^ n := by
  obtain ⟨R, hR, hr⟩ := hc m K n s hm hp hK
  have hpresent (S : W) : ∃ z : Fin s → ℂ, Sorted m z ∧ univ.image z = S.val :=
    ProbeOrder.sort hm S.val (hw _ S.property).1 (hw _ S.property).2.1 (hs _ S.property)
  choose z hz he using hpresent
  have hproj (S : W) : Projected Ω K n (z S) :=
    ht (z S) (hz S).inj (by rw [he]; exact hw _ S.property)
  unfold Projected at hproj
  choose c hzero hcost hcut using hproj
  have htrial (S : W) (ω : Ω) : ∃ t : Trial m (z S) (c S ω), t.record ∈ R :=
    hr _ _ (hz S).inj (hz S).root (hzero S ω) (hcost S ω)
  choose t ht' using htrial
  let E := fun S => (⟨t S, hcut S⟩ : Experiment m (z S) (c S))
  have hi : Function.Injective z := by
    intro U V huv
    apply Subtype.ext
    rw [← he U, ← he V, huv]
  have hb := ProbeOrder.count hm R z hz hi c E ht'
  rw [Fintype.card_coe] at hb
  apply hb.trans
  rw [← pow_mul, Nat.mul_comm 16 n, pow_mul, mul_pow 32 (C^2) n, ← pow_mul C 2 n,
    Nat.mul_comm 2 n, pow_mul]
  exact Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsn) (Nat.pow_le_pow_left hR 2)) _

private theorem all_sizes (W : Finset (Finset ℂ)) (hw : ∀ S ∈ W, S.card ≤ n)
    (hf : ∀ s ≤ n, (W.filter (fun S => S.card = s)).card ≤ K ^ n) :
    W.card ≤ (2 * K) ^ n := by
  have hsub : W.image Finset.card ⊆ range (n + 1) := by
    intro s hs
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (Nat.lt_succ_of_le (hw _ hS))
  have hsize : (W.image Finset.card).card ≤ 2 ^ n := by
    apply (card_le_card hsub).trans
    rw [card_range]
    exact Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  calc
    W.card = ∑ s ∈ W.image Finset.card, (W.filter fun S => S.card = s).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ _s ∈ W.image Finset.card, K ^ n :=
      sum_le_sum fun s hs => hf s (Nat.le_of_lt_succ (mem_range.mp (hsub hs)))
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_pow]
      exact Nat.mul_le_mul_right _ hsize

/-- Uniform exponential bound for all finite samples of normalized
supports, independent of the squarefree ambient order. -/
theorem bound : ∃ C : ℕ, 1 ≤ C ∧ Bound C := by
  obtain ⟨C, hC, hc⟩ := Unity.ProbeBlock.compressed
  obtain ⟨K, hK, hk⟩ := Unity.ProbeScale.scale C hC
  let A := (32 * C ^ 2) ^ 16
  let B := K + 2 * A
  refine ⟨B, hK.trans (Nat.le_add_right _ _), ?_⟩
  intro H P m d n hH hP hm hd hcop hhi hlo W hw
  obtain ⟨q, hq, hq', Ω, fΩ, hΩ, L, hb, hL⟩ := Unity.ProbeMap.exists_probe hd
  let _ : Fintype Ω := fΩ
  let _ : Nonempty Ω := hΩ
  have hPK : (2 * H) ^ K ≤ P :=
    (Nat.pow_le_pow_right (by omega : 0 < 2 * H) (show K ≤ B from Nat.le_add_right _ _)).trans hP
  have hthin : ∀ p ∈ m.primeFactors, (C * (H * q)) ^ C ≤ p :=
    fun p hp => (hk H P d q hH hPK hd hlo hq').trans (hhi p hp).le
  have ht (s : ℕ) (z : Fin s → ℂ) (hi : Function.Injective z)
      (hv : Valid m d H n (univ.image z)) : Projected Ω (H * q) n z :=
    Unity.ProbeCoeffs.aggregate hH hq (Nat.pos_of_ne_zero hm.ne_zero) hcop L hb hL z hi hv
  apply le_trans _ (Nat.pow_le_pow_left (show 2 * A ≤ B from Nat.le_add_left _ _) n)
  apply all_sizes W (fun _ h => (hw _ h).card_le)
  intro s hs
  exact one_size hm (Nat.mul_pos hH hq) hc hthin (ht s) _
    (fun _ h => hw _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2) hs

end Unity.ProbeSupport
