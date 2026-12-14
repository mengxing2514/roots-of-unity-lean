module

public import UnityRelations.RowSpacePeel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Counting multisets by their independent blocks

The target dimension after a step is at most the length of the block
just removed. Its cost is therefore paid once. The binary factor counts
possible compositions of the original length.
-/

@[expose] public section

noncomputable section
namespace Unity.RowSpace
open scoped Classical
open Finset Module
variable {m : ℕ} {C ρ : ℝ}

private theorem binary_sum (n : ℕ) :
    (∑ i ∈ range n, (2 : ℝ) ^ (n - (i+1))) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_succ]
    linarith only [ih]

private theorem split_cost {i n : ℕ} (hi : i ≤ n) (b : ℕ) (C ρ : ℝ) :
    C^(b+i) * ρ^i * (C^i * (C^2*ρ)^(n-i) * 2^(n-i)) =
      C^b * (C^2*ρ)^n * 2^(n-i) := by
  have he : (C^2*ρ)^i * (C^2*ρ)^(n-i) = (C^2*ρ)^n := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [← he,pow_add,mul_pow (C^2) ρ i,← pow_mul C 2 i,Nat.mul_comm 2 i,pow_mul]
  ring

/-- Group independent blocks by length. The contribution at length i
is bounded by a geometric weight, with ratio one half. -/
private theorem count_blocks (h : IndependentBound C m ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (W : Submodule ℚ ℂ) [Module.Finite ℚ W] (u : ℕ) (B : Finset (Finset ℂ))
    (hb : ∀ T ∈ B, 0 < T.card ∧ T.card ≤ u ∧ IndependentRow m W T)
    (g : Finset ℂ → ℝ)
    (hg : ∀ T ∈ B, g T ≤ C^T.card * (C^2*ρ)^(u-T.card) * 2^(u-T.card)) :
    ∑ T ∈ B, g T ≤ C^(finrank ℚ W) * (C^2*ρ)^u * 2^u := by
  have hn : 0 ≤ C := zero_le_one.trans hC
  have hmap : ∀ T ∈ B, T.card - 1 ∈ range u := by
    intro T hT
    obtain ⟨h₁,h₂,_⟩ := hb T hT
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun T => T.card - 1) hmap g]
  refine le_trans (b := ∑ i ∈ range u, C^(finrank ℚ W) * (C^2*ρ)^u * 2^(u-(i+1))) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    let B' := B.filter (fun T => T.card - 1 = i)
    have hi' : i+1 ≤ u := mem_range.mp hi
    have he (T : Finset ℂ) (hT : T ∈ B') : T.card = i+1 := by
      obtain ⟨hTB,hTi⟩ := mem_filter.mp hT
      have ht := (hb T hTB).1
      omega
    have hc := h W (i+1) (Nat.succ_pos _) B' (fun T hT =>
      ⟨he T hT, (hb T (mem_filter.mp hT).1).2.2⟩)
    let K := C^(i+1) * (C^2*ρ)^(u-(i+1)) * 2^(u-(i+1))
    have hk : 0 ≤ K := by unfold K; positivity
    calc
      _ ≤ ∑ _ ∈ B', K := by
        refine sum_le_sum fun T hT => ?_
        exact (hg T (mem_filter.mp hT).1).trans_eq (by rw [he T hT])
      _ = (B'.card : ℝ) * K := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C^(finrank ℚ W + (i+1)) * ρ^(i+1) * K :=
        mul_le_mul_of_nonneg_right hc hk
      _ = _ := split_cost hi' _ C ρ
  · rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [binary_sum u]

/-- The original target dimension is paid only in the first factor.
The exponent of ρ is exactly the length, also for repeated roots. -/
theorem IndependentBound.count (h : IndependentBound C m ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (u : ℕ) (W : Submodule ℚ ℂ) [Module.Finite ℚ W] (F : Finset (Multiset ℂ))
    (hf : ∀ S ∈ F, S.card = u ∧ Row m W S) :
    (F.card : ℝ) ≤ C^(finrank ℚ W) * (C^2*ρ)^u * 2^u := by
  induction u using Nat.strong_induction_on generalizing W F with
  | ind u ih =>
    by_cases hu : u = 0
    · subst u
      have hcard : F.card ≤ 1 := Finset.card_le_one.mpr fun S hS T hT =>
        (Multiset.card_eq_zero.mp (hf S hS).1).trans
          (Multiset.card_eq_zero.mp (hf T hT).1).symm
      simpa only [pow_zero,mul_one] using
        (le_trans (show (F.card : ℝ) ≤ 1 by exact_mod_cast hcard)
          (one_le_pow₀ hC (n := finrank ℚ W)))
    have hx (S : Multiset ℂ) : ∃ T : Finset ℂ, S ∈ F →
        T.Nonempty ∧ T.val ≤ S ∧ IndependentRow m W T ∧
          Row m (Submodule.span ℚ (T : Set ℂ)) (S - T.val) := by
      by_cases hs : S ∈ F
      · obtain ⟨hc,hr⟩ := hf S hs
        obtain ⟨T,hT⟩ := hr.peel (fun h => hu (hc.symm.trans (Multiset.card_eq_zero.mpr h)))
        exact ⟨T,fun _ => hT⟩
      · exact ⟨∅, fun h => (hs h).elim⟩
    let pick := fun S => Classical.choose (hx S)
    have hp (S : Multiset ℂ) := Classical.choose_spec (hx S)
    let B := F.image pick
    let fiber := fun T => F.filter (fun S => pick S = T)
    have hB (T : Finset ℂ) (hT : T ∈ B) :
        0 < T.card ∧ T.card ≤ u ∧ IndependentRow m W T := by
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
      obtain ⟨hn,hsub,hind,_⟩ := hp S hS
      exact ⟨Finset.card_pos.mpr hn, (Multiset.card_le_card hsub).trans_eq (hf S hS).1,hind⟩
    have he : F.card = ∑ T ∈ B, (fiber T).card :=
      card_eq_sum_card_fiberwise (f := pick) (fun S hS => mem_image_of_mem pick hS)
    rw [he,Nat.cast_sum]
    refine count_blocks h hC hρ W u B hB (fun T => (fiber T).card) ?_
    intro T hT
    obtain ⟨ht,_,_⟩ := hB T hT
    let rest := fun S : Multiset ℂ => S - T.val
    let U := Submodule.span ℚ (T : Set ℂ)
    have hp' (S : Multiset ℂ) (hs : S ∈ fiber T) : T.val ≤ S ∧ Row m U (rest S) := by
      obtain ⟨hsF,heq⟩ := mem_filter.mp hs
      subst T
      exact ⟨(hp S hsF).2.1,(hp S hsF).2.2.2⟩
    have hi : Set.InjOn rest (fiber T : Set (Multiset ℂ)) := by
      intro S hs S' hs' heq
      have h₁ : rest S + T.val = S := Multiset.sub_add_cancel (hp' S hs).1
      have h₂ : rest S' + T.val = S' := Multiset.sub_add_cancel (hp' S' hs').1
      exact h₁.symm.trans ((congrArg (fun z => z + T.val) heq).trans h₂)
    have hr : ∀ R ∈ (fiber T).image rest, R.card = u - T.card ∧ Row m U R := by
      intro R hR
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hR
      refine ⟨?_,(hp' S hs).2⟩
      unfold rest
      rw [Multiset.card_sub (hp' S hs).1, card_val, (hf S (mem_filter.mp hs).1).1]
    have hd : finrank ℚ U ≤ T.card := finrank_span_finset_le_card (R := ℚ) T
    have hu' : u - T.card < u := Nat.sub_lt (Nat.pos_of_ne_zero hu) ht
    have hb := ih (u - T.card) hu' U ((fiber T).image rest) hr
    rw [card_image_of_injOn hi] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hd) (by positivity)) (by positivity))

/-- The independent-set estimate implies the same estimate for all
multisets, with a change of the absolute constant only. -/
theorem IndependentBound.bound (h : IndependentBound C m ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ) :
    Bound (2*C^2) m ρ := by
  intro W _ u F hf
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hbig : C ≤ 2*C^2 := by nlinarith
  refine (h.count hC hρ u W F hf).trans ?_
  rw [pow_add]
  calc
    _ = C^(finrank ℚ W) * (2*C^2)^u * ρ^u := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC' hbig _) (by positivity)) (by positivity)

end Unity.RowSpace
end
