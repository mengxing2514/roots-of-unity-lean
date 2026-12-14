module

public import UnityRelations.ProbeBlockAnchors
public import UnityRelations.HeightUpper

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

open Unity.HeightUpper.Scalar Unity.WeightedField

abbrev Packet := Σ _ : Word ℤ, ℕ → ℂ

def blank : Packet := ⟨0,1⟩
def single : Packet := ⟨0,0⟩

def pool (W : Finset (Word ℤ)) : Finset Packet :=
  insert blank (insert single (W.sigma fun w => anchors w.card))

def expense (H : ℕ) (b : Packet) : ℕ := cost H b.1

theorem card_le_cost (H : ℕ) (w : Word ℤ) : w.card ≤ cost H w := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons x w ih =>
    rw [Multiset.card_cons, ← Multiset.singleton_add, map_add]
    have he : cost H {x} = depth H x.1 := by simp [cost]
    rw [he]
    rw [Nat.add_comm w.card]
    exact Nat.add_le_add (depth_pos _ _) ih

private theorem insert_mass (b : Packet) (S : Finset Packet) (f : Packet → ℝ)
    (hb : f b = 1) : ∑ x ∈ insert b S, f x ≤ 1 + ∑ x ∈ S, f x := by
  by_cases h : b ∈ S
  · rw [insert_eq_of_mem h]
    exact le_add_of_nonneg_left zero_le_one
  · rw [sum_insert h, hb]

theorem pool_mass {C H : ℕ} (W : Finset (Word ℤ))
    (hW : ∑ w ∈ W, (C : ℝ)⁻¹ ^ cost H w ≤ 1) :
    ∑ b ∈ pool W, (4 * (C : ℝ))⁻¹ ^ expense H b ≤ 3 := by
  let r := (4 * (C : ℝ))⁻¹
  let f (b : Packet) := r ^ expense H b
  let S := W.sigma (fun w => anchors w.card)
  have hmass : ∑ b ∈ S, f b ≤ 1 := by
    rw [show S = W.sigma (fun w => anchors w.card) from rfl, sum_sigma]
    refine (sum_le_sum ?_).trans hW
    intro w _
    change ∑ _a ∈ anchors w.card, r ^ cost H w ≤ _
    rw [sum_const, nsmul_eq_mul]
    have ha : ((anchors w.card).card : ℝ) ≤ (4 : ℝ) ^ cost H w := by
      exact_mod_cast (card_anchors w.card).trans
        (Nat.pow_le_pow_right (by decide : 0 < 4) (card_le_cost H w))
    calc
      _ ≤ 4 ^ cost H w * r ^ cost H w := mul_le_mul_of_nonneg_right ha (by unfold r; positivity)
      _ = _ := by rw [← mul_pow]; unfold r; rw [mul_inv, ← mul_assoc]; norm_num
  have h1 := insert_mass single S f (by simp [f, expense, single])
  have h2 := insert_mass blank (insert single S) f (by simp [f, expense, blank])
  change ∑ b ∈ insert blank (insert single S), f b ≤ 3
  linarith only [hmass, h1, h2]

def assignments (s H n : ℕ) (W : Finset (Word ℤ)) : Finset (Fin s → Packet) :=
  (Fintype.piFinset (fun _ : Fin s => pool W)).filter fun f => (∑ i, expense H (f i)) ≤ n

theorem card_assignments {C H n s : ℕ} (hC : 1 ≤ C) (hs : s ≤ n)
    (W : Finset (Word ℤ)) (hW : ∑ w ∈ W, (C : ℝ)⁻¹ ^ cost H w ≤ 1) :
    (assignments s H n W).card ≤ (12*C)^n := by
  let r := (4 * (C : ℝ))⁻¹
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  have hp : (0 : ℝ) < 4 * C := by linarith only [hC']
  have hr : 0 ≤ r := (inv_pos.mpr hp).le
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC'])
  let A := assignments s H n W
  have hmass : ∑ f ∈ A, r ^ n ≤ (3 : ℝ)^n := by
    calc
      _ ≤ ∑ f ∈ A, ∏ i, r ^ expense H (f i) := by
        apply sum_le_sum
        intro f hf
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one hr hr' (mem_filter.mp hf).2
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin s => pool W), ∏ i, r ^ expense H (f i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          prod_nonneg fun _ _ => pow_nonneg hr _
      _ = ∏ _i : Fin s, ∑ b ∈ pool W, r ^ expense H b :=
        (Finset.prod_univ_sum (κ := fun _ : Fin s => Packet)
          (fun _ => pool W) (fun _ b => r ^ expense H b)).symm
      _ ≤ (3 : ℝ)^s := by
        rw [prod_const, card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr _) (pool_mass W hW) s
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs
  unfold r at hmass
  rw [sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp n),
    ← mul_pow, ← mul_assoc] at hmass
  norm_num at hmass
  exact_mod_cast hmass

end Unity.ProbeBlock
end
