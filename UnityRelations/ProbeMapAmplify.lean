module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Amplifying finite probes and choosing signs -/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Finset
open scoped Classical

/-- The first two terms of the binomial expansion suffice for amplification. -/
private theorem first_two (b g q : ℕ) :
    (b + q*g) * b^q ≤ b * (b+g)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = b * ((b + q*g) * b^q + g * b^q) := by ring
      _ ≤ b * (b * (b+g)^q + g * (b+g)^q) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add ih
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)))
      _ = _ := by ring

private theorem half_miss {b g q : ℕ} (hq : 0 < q) (hg : b + g ≤ q*g) :
    2 * b^q ≤ (b+g)^q := by
  by_cases hb : b = 0
  · simp [hb, zero_pow (Nat.ne_of_gt hq)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hb)
  rw [← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (show b*2 ≤ b + q*g by omega)) (first_two b g q)

private theorem trials {Ω : Type} [Fintype Ω] {d φ q : ℕ}
    (hd : 0 < d) (hφ : 0 < φ) (hq : d ≤ q * φ)
    (P : Ω → Prop) [DecidablePred P] (h : φ * Fintype.card Ω ≤ d * (univ.filter P).card) :
    Fintype.card (Fin q → Ω) ≤ 2 * (univ.filter fun f : Fin q → Ω => ∃ j, P (f j)).card := by
  have hq0 : 0 < q := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at hq
    omega
  let B := univ.filter fun x => ¬P x
  let G := univ.filter P
  have he : B.card + G.card = Fintype.card Ω := by
    rw [add_comm]
    exact (card_filter_add_card_filter_not P).trans card_univ
  have hsize : B.card + G.card ≤ q * G.card := by
    rw [he]
    apply Nat.le_of_mul_le_mul_left _ hφ
    refine h.trans ((Nat.mul_le_mul_right _ hq).trans ?_)
    exact le_of_eq (by ring)
  have hbad : (univ.filter fun f : Fin q → Ω => ¬∃ j, P (f j)).card ≤ B.card^q := by
    refine le_trans (card_le_card (t := Fintype.piFinset fun _ : Fin q => B) ?_) ?_
    · intro f hf
      have hs := (mem_filter.mp hf).2
      exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr
        ⟨mem_univ _, fun hj => hs ⟨j, hj⟩⟩
    · simp
  have hb := (Nat.mul_le_mul_left 2 hbad).trans (half_miss hq0 hsize)
  rw [he] at hb
  have ht := card_filter_add_card_filter_not (s := univ)
    (fun f : Fin q → Ω => ∃ j, P (f j))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at ht
  rw [Fintype.card_fun, Fintype.card_fin]
  omega

private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem signed_half {J : Type} [Fintype J] [DecidableEq J] (c : J → ℂ) (hc : ∃ j, c j ≠ 0) :
    Fintype.card (J → Bool) ≤
      2 * (univ.filter fun f : J → Bool => (∑ j, (sign (f j) : ℂ) * c j) ≠ 0).card := by
  obtain ⟨j, hj⟩ := hc
  let flip (f : J → Bool) : J → Bool := fun x => if x = j then !(f x) else f x
  have hi : Function.Involutive flip := by
    intro f
    funext x
    by_cases hx : x = j <;> simp [flip, hx]
  let P := fun f : J → Bool => (∑ x, (sign (f x) : ℂ) * c x) ≠ 0
  have hle : (univ.filter fun f => ¬P f).card ≤ (univ.filter P).card := by
    refine card_le_card_of_injOn flip ?_ hi.injective.injOn
    intro f hf
    have hz : (∑ x, (sign (f x) : ℂ) * c x) = 0 :=
      not_ne_iff.mp (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (∑ x, (sign (flip f x) : ℂ) * c x) ≠ 0
    rw [← sub_zero (∑ x, (sign (flip f x) : ℂ) * c x), ← hz, ← sum_sub_distrib,
      sum_eq_single j]
    · rw [hz, ← sub_mul]
      refine mul_ne_zero ?_ hj
      cases h : f j <;> norm_num [flip, h, sign]
    · intro x _ hx
      simp [flip, hx]
    · simp
  have ht := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at ht
  change Fintype.card (J → Bool) ≤ 2 * (univ.filter P).card
  omega

private theorem cards {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ x : A, (univ.filter fun y : B => P (x,y)).card := by
  have hind {T : Type} [Fintype T] (Q : T → Prop) [DecidablePred Q] :
      (univ.filter Q).card = ∑ t, if Q t then (1 : ℕ) else 0 := by
    rw [← sum_filter, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one]
  rw [hind, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => (hind _).symm

private theorem combine {A B : Type} [Fintype A] [Fintype B] (G : Finset A)
    (hG : Fintype.card A ≤ 2 * G.card)
    (P : A × B → Prop) [DecidablePred P]
    (hP : ∀ x ∈ G, Fintype.card B ≤ 2 * (univ.filter fun y => P (x,y)).card) :
    Fintype.card (A × B) ≤ 4 * (univ.filter P).card := by
  rw [Fintype.card_prod, cards]
  calc
    _ ≤ 2 * G.card * Fintype.card B := Nat.mul_le_mul_right _ hG
    _ = ∑ _ ∈ G, 2 * Fintype.card B := by
      rw [sum_const_nat (m := 2 * Fintype.card B) (fun _ _ => rfl)]
      ring
    _ ≤ ∑ x ∈ G, 4 * (univ.filter fun y => P (x,y)).card := by
      apply sum_le_sum
      intro x hx
      have := hP x hx
      omega
    _ ≤ ∑ x, 4 * (univ.filter fun y => P (x,y)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = _ := (mul_sum _ _ _).symm

/-- Independent repetitions detect a nonzero vector at least half the time.
Conditionally on detection, changing a single sign gives a nonzero scalar sum
for at least half of all sign choices. -/
theorem amplify {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] {d φ q : ℕ}
    (hd : 0 < d) (hφ : 0 < φ) (hq : d ≤ q * φ) :
    ∃ Γ : Type, ∃ _ : Fintype Γ, Nonempty Γ ∧
      ∃ pick : Γ → Fin q → Ω, ∃ coin : Γ → Fin q → I → ℤ,
        (∀ g b i, (coin g b i).natAbs ≤ 1) ∧
        ∀ a : Ω → I → ℂ,
          φ * Fintype.card Ω ≤ d * (univ.filter (fun ω => ∃ i, a ω i ≠ 0)).card →
          Fintype.card Γ ≤ 4 * (univ.filter (fun g =>
            (∑ b, ∑ i, (coin g b i : ℂ) * a (pick g b) i) ≠ 0)).card := by
  refine ⟨(Fin q → Ω) × ((Fin q × I) → Bool), inferInstance, inferInstance, Prod.fst,
    fun g b i => sign (g.2 (b,i)), ?_, ?_⟩
  · intro g b i
    cases h : g.2 (b,i) <;> simp [sign, h]
  intro a ha
  have ht := trials hd hφ hq (fun ω => ∃ i, a ω i ≠ 0) ha
  refine combine _ ht _ ?_
  intro f hf
  obtain ⟨b, i, hi⟩ := (mem_filter.mp hf).2
  have h := signed_half (fun j : Fin q × I => a (f j.1) j.2) ⟨(b, i), hi⟩
  simp only [Fintype.sum_prod_type] at h
  exact h

end Unity.ProbeMap
end
