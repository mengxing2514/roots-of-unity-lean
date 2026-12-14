module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Finite counting utilities for the support-compression argument.
The half-retention is paid once per level, after all records have
been grouped. The weighted binomial bound avoids a size-by-size
rounding loss for small records. -/

namespace Unity.RoughFinite

open Finset Real
open scoped Classical BigOperators
noncomputable section

variable {A B R : Type*} [DecidableEq R]

theorem common_half (F : Finset A) (U : Finset B) (hU : U.Nonempty)
    (cost : A → B → ℝ) {T : ℝ} (hT : 0 < T) (hn : ∀ x ∈ F, ∀ y ∈ U, 0 ≤ cost x y)
    (havg : ∀ x ∈ F, ∑ y ∈ U, cost x y ≤ U.card * T) :
    ∃ y ∈ U, F.card ≤ 2 * (F.filter (fun x => cost x y ≤ 2 * T)).card := by
  let Good (x : A) := U.filter fun y => cost x y ≤ 2*T
  let Bad (x : A) := U.filter fun y => ¬ cost x y ≤ 2*T
  have hrow (x : A) (hx : x ∈ F) : U.card ≤ 2 * (Good x).card := by
    have hh : ((Bad x).card : ℝ) * (2*T) ≤ (U.card : ℝ) * T := by
      calc
        _ = ∑ _ ∈ Bad x, 2*T := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ Bad x, cost x y := sum_le_sum fun y hy =>
          (lt_of_not_ge (mem_filter.mp hy).2).le
        _ ≤ ∑ y ∈ U, cost x y := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun y hy _ => hn x hx y hy)
        _ ≤ _ := havg x hx
    have hr : (2*(Bad x).card : ℝ) ≤ U.card := le_of_mul_le_mul_right (by linarith only [hh]) hT
    have hi : 2*(Bad x).card ≤ U.card := by exact_mod_cast hr
    have he : (Good x).card + (Bad x).card = U.card := card_filter_add_card_filter_not (s := U) _
    omega
  let g (y : B) := (F.filter (fun x => cost x y ≤ 2*T)).card
  obtain ⟨y,hy,hmax⟩ := U.exists_max_image g hU
  have hv : ∑ x ∈ F, (Good x).card = ∑ y ∈ U, g y := by
    calc
      _ = ∑ x ∈ F, ∑ y ∈ U, (if cost x y ≤ 2*T then (1 : ℕ) else 0) := by
        simp only [Good,Finset.sum_boole,Nat.cast_id]
      _ = ∑ y ∈ U, ∑ x ∈ F, (if cost x y ≤ 2*T then (1 : ℕ) else 0) := sum_comm
      _ = _ := by simp only [g,Finset.sum_boole,Nat.cast_id]
  have H : F.card * U.card ≤ U.card * (2 * g y) := calc
    _ = ∑ _ ∈ F, U.card := by simp
    _ ≤ ∑ x ∈ F, 2 * (Good x).card := sum_le_sum hrow
    _ = 2 * ∑ y ∈ U, g y := by rw [← mul_sum,hv]
    _ ≤ ∑ _ ∈ U, 2*g y := by
      rw [mul_sum]
      apply sum_le_sum
      exact fun t ht => Nat.mul_le_mul_left _ (hmax t ht)
    _ = _ := by simp
  exact ⟨y,hy,Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm F.card U.card] using H) (card_pos.mpr hU)⟩

theorem fibre_bound (F G : Finset A) (hhalf : F.card ≤ 2 * G.card)
    (encode : A → R) (D : Finset R) (hD : G.image encode ⊆ D)
    {C : ℕ} (hf : ∀ k ∈ D, (G.filter (fun a => encode a = k)).card ≤ C) :
    F.card ≤ 2 * D.card * C := by
  have he : G.card = ∑ k ∈ D, (G.filter (fun a => encode a = k)).card := by
    have H : ∑ k ∈ D, ∑ a ∈ G with encode a = k, (1 : ℕ) = ∑ a ∈ G, (1 : ℕ) :=
      sum_fiberwise_of_maps_to (fun a ha => hD (mem_image.mpr ⟨a,ha,rfl⟩)) _
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using H.symm
  calc
    F.card ≤ 2 * G.card := hhalf
    _ = 2 * ∑ k ∈ D, (G.filter (fun a => encode a = k)).card := by rw [← he]
    _ ≤ 2 * ∑ _ ∈ D, C := Nat.mul_le_mul_left _ (sum_le_sum hf)
    _ = _ := by simp [Nat.mul_assoc]

theorem sparse_binomial (M k : ℕ) {H z : ℝ} (hH : 0 ≤ H) (hz : 0 < z) (hz' : z ≤ 1) :
    ∑ j ∈ range (k+1), (M.choose j : ℝ) * H ^ j ≤ (1+H*z)^M / z^k := by
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  rw [sum_mul]
  have hdot (j : ℕ) (hj : j ∈ range (k+1)) :
      ((M.choose j : ℝ) * H ^ j) * z^k ≤ (M.choose j : ℝ) * (H*z)^j := by
    rw [mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_of_le_one hz.le hz' (Nat.le_of_lt_succ (mem_range.mp hj))
  refine (sum_le_sum hdot).trans ?_
  have he : (∑ j ∈ range (k+1), (M.choose j : ℝ) * (H*z)^j) =
      ∑ j ∈ (range (k+1)).filter (· ≤ M), (M.choose j : ℝ) * (H*z)^j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hbad
    have hc : M < j := lt_of_not_ge (fun h => hbad (mem_filter.mpr ⟨hj,h⟩))
    simp [Nat.choose_eq_zero_of_lt hc]
  rw [he]
  calc
    _ ≤ ∑ j ∈ range (M+1), (M.choose j : ℝ) * (H*z)^j := by
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr
        (Nat.lt_succ_of_le (mem_filter.mp hj).2)) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [add_comm 1,add_pow]
      simp [mul_comm]

end
end Unity.RoughFinite
