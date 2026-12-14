module

public import UnityRelations.HeightTailFixed
public import UnityRelations.HeightSupportBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For long tuples, first choose the support and then its multiplicities.
Since the length exceeds the cutoff, recording the single final
coefficient costs at most two to the power of the length.
-/

@[expose] public section
noncomputable section
namespace Unity.HeightTail
open Finset Unity.Variable Unity.VariableCounting Unity.HeightSupport
open scoped Classical

variable {P H k C : ℕ} {K : ℝ}

private theorem traces (P : ℕ) (A : Finset ℂ) (hA : A.card ≤ k+1)
    (F : Finset (Fin (k+1) → ℂ)) (hf : ∀ z ∈ F, support P z = A) :
    (F.image (trace P)).card ≤ 4^(k+1) := by
  let U := F.image (trace P)
  let count := fun (T : Multiset ℂ) (a : A) => T.count a.val
  have hs (T) (ht : T ∈ U) : ∀ x ∈ T, x ∈ A := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    intro x hx
    unfold trace coarse tail at hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
    rw [← hf z hz]
    exact mem_image.mpr ⟨i.castSucc, mem_univ _, rfl⟩
  have hi : Set.InjOn count (↑U : Set (Multiset ℂ)) := by
    intro T ht V hv he
    apply Multiset.ext.mpr
    intro x
    by_cases hx : x ∈ A
    · exact congrFun he ⟨x, hx⟩
    · rw [Multiset.count_eq_zero_of_notMem (fun h => hx (hs T ht x h)),
        Multiset.count_eq_zero_of_notMem (fun h => hx (hs V hv x h))]
  refine (card_image_of_injOn hi).symm.trans_le (lengths A _ _ hA ?_)
  intro u hu
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hu
  rw [sum_coe_sort A (fun x => T.count x), Multiset.sum_count_eq_card (hs T ht)]
  obtain ⟨z, _, rfl⟩ := mem_image.mp ht
  rw [trace, coarse_card]
  exact Nat.le_succ _

private theorem last_choices (hk : H ≤ k) (F : Finset (Fin (k+1) → ℂ))
    (c : (Fin (k+1) → ℂ) → Fin (k+1) → ℤ) (hc : ∀ z ∈ F, Witness H z (c z)) :
    (F.image (fun z => c z (Fin.last k))).card ≤ 2^(k+1) := by
  let U := F.image (fun z => c z (Fin.last k))
  let code := fun l : ℤ => (l + H).toNat
  have hs (l) (hl : l ∈ U) : l.natAbs ≤ H := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hl
    exact ((hc z hz).2.1 _).2
  have hi : Set.InjOn code (↑U : Set ℤ) := by
    intro l hl b hb he
    have := hs l hl
    have := hs b hb
    dsimp [code] at he
    omega
  have hsub : U.image code ⊆ range (2^(k+1)) := by
    intro n hn
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hn
    have h := hs l hl
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    rw [mem_range, pow_succ]
    dsimp [code]
    omega
  exact (card_image_of_injOn hi).symm.trans_le ((card_le_card hsub).trans_eq (card_range _))

theorem large_sample (hK : 1 ≤ K) (hP : 2 ≤ P) (hk : H ≤ k)
    (hb : TailBound K P H (k+1)) (F : Finset (Fin (k+1) → ℂ))
    (hf : (F : Set (Fin (k+1) → ℂ)) ⊆ Bounded H (k+1))
    (hs : (F.image (support P)).card ≤ C^(k+1)) :
    (F.card : ℝ) ≤ (C : ℝ)^(k+1) * (4^(k+1) * (2^(k+1) *
      (k.factorial * (K * Real.log (2 * (P : ℝ))) ^ k))) := by
  have hk0 := zero_le_one.trans hK
  have hl : 0 ≤ Real.log (2 * (P : ℝ)) :=
    Real.log_nonneg (by
      have h : (2 : ℝ) ≤ P := by exact_mod_cast hP
      linarith)
  have hex : ∀ z ∈ F, ∃ c, Witness H z c := by
    intro z hz
    obtain ⟨c, hc⟩ := (hf hz).2.2
    exact ⟨c, hf hz, hc⟩
  choose! c hc using hex
  refine RoughTree.fibres F (support P) (by positivity) (by exact_mod_cast hs) ?_
  intro A ha
  have hA : A.card ≤ k+1 := by
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha
    exact card_image_le.trans (by simp)
  let G := F.filter fun z => support P z = A
  have ht := traces P A hA G (fun z hz => (mem_filter.mp hz).2)
  refine RoughTree.fibres G (trace P) (by positivity) (by exact_mod_cast ht) ?_
  intro T _
  let U := G.filter fun z => trace P z = T
  have hu (z) (hz : z ∈ U) : Witness H z (c z) :=
    hc z (mem_filter.mp (mem_filter.mp hz).1).1
  have hm := last_choices hk U c hu
  refine RoughTree.fibres U (fun z => c z (Fin.last k)) (by positivity)
    (by exact_mod_cast hm) ?_
  intro l _
  exact fixed hK hP hb _ c (fun z hz => hu z (mem_filter.mp hz).1) T l
    (fun _ hz => ⟨(mem_filter.mp (mem_filter.mp hz).1).2, (mem_filter.mp hz).2⟩)

theorem large (hC : 1 ≤ C) (hK : 1 ≤ K) (hP : 2 ≤ P) (hH : H ≤ P) (hk : P ≤ k)
    (hb : TailBound K P H (k+1)) (F : Finset (Fin (k+1) → ℂ))
    (hf : (F : Set (Fin (k+1) → ℂ)) ⊆ Bounded H (k+1))
    (hs : (F.image (support P)).card ≤ C^(k+1)) :
    (F.card : ℝ) ≤ (k.factorial : ℝ) *
      (((8 * (C : ℝ))^2 * K) * Real.log (2 * (P : ℝ))) ^ k := by
  have h8 : (1 : ℝ) ≤ 8 * C := by
    have h : (1 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have hu : (8 * (C : ℝ))^(k+1) ≤ ((8 * (C : ℝ))^2)^k := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h8 (by omega)
  have hk0 := zero_le_one.trans hK
  have hl : 0 ≤ Real.log (2 * (P : ℝ)) :=
    Real.log_nonneg (by
      have h : (2 : ℝ) ≤ P := by exact_mod_cast hP
      linarith)
  refine (large_sample hK hP (hH.trans hk) hb F hf hs).trans ?_
  let V := (k.factorial : ℝ) * (K * Real.log (2 * (P : ℝ))) ^ k
  calc
    _ = (8 * (C : ℝ))^(k+1) * V := by
      change _ * (_ * (_ * V)) = _
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
      ring
    _ ≤ ((8 * (C : ℝ)) ^ 2)^k * V := mul_le_mul_of_nonneg_right hu (by dsimp [V]; positivity)
    _ = _ := by
      dsimp [V]
      rw [mul_assoc ((8 * (C : ℝ))^2) K, mul_pow ((8 * (C : ℝ))^2)]
      ring

end Unity.HeightTail
