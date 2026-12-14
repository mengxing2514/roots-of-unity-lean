module

public import UnityRelations.RoughMetric

@[expose] public section
namespace Unity.RoughLocalized

open Finset Real CyclotomicBox CyclotomicGram RoughMetric
open scoped BigOperators Classical
noncomputable section

variable {P W : Type} [Fintype P] [DecidableEq W] (n : P → ℕ)

abbrev Position := W × Digits n

def posDist (L : ℝ) (x y : Position (W := W) n) : ℝ :=
  logDist n x.2 y.2 + if x.1 = y.1 then 0 else L

@[instance_reducible] def metric (L : ℝ) (hL : 0 ≤ L) : PseudoMetricSpace (Position (W := W) n) where
  dist := posDist n L
  dist_self := by intro x; simp [posDist,logDist]
  dist_comm := by
    intro x y
    have h : logDist n x.2 y.2 = logDist n y.2 x.2 := (pseudoMetric n).dist_comm _ _
    simp [posDist,h,eq_comm]
  dist_triangle := by
    intro x y z
    have hd : logDist n x.2 z.2 ≤ logDist n x.2 y.2 + logDist n y.2 z.2 :=
      (pseudoMetric n).dist_triangle _ _ _
    have h : (if x.1 = z.1 then (0:ℝ) else L) ≤
        (if x.1 = y.1 then 0 else L)+(if y.1 = z.1 then 0 else L) := by
      by_cases hxy : x.1=y.1 <;> by_cases hyz : y.1=z.1 <;>
        by_cases hxz : x.1=z.1 <;> simp_all
    change _ ≤ _
    unfold posDist
    linarith

def entry (x y : Position (W := W) n) : ℝ :=
  if x.1 = y.1 then gram n x.2 y.2 else 0

theorem entry_self (x : Position (W := W) n) : entry n x x = 1 := by
  simp [entry,gram_self]

theorem row_eq_of_bound {x y : Position (W := W) n} {L r : ℝ} (h : posDist n L x y ≤ r)
    (hr : r < L) : x.1 = y.1 := by
  by_contra! he
  rw [posDist,ite_eq_right he] at h
  linarith [logDist_nonneg n x.2 y.2]

theorem entry_far (L : ℝ) (hn : ∀ p, 2 ≤ n p) (x y : Position (W := W) n) :
    |entry n x y| ≤ exp (-posDist n L x y/2) := by
  by_cases h : x.1=y.1
  · simpa [entry,posDist,h] using gram_far n hn x.2 y.2
  · simp [entry,h,(exp_pos _).le]

variable [DecidableEq P]

theorem entry_off (hn : ∀ p, 0 < n p) {D : ℝ} (hD : 0 < D)
    (hDh : ∀ p, D ≤ n p) {x y : Position (W := W) n} (hne : x ≠ y) :
    |entry n x y| ≤ D⁻¹ := by
  by_cases h : x.1=y.1
  · simp only [entry,ite_eq_left h]
    exact gram_off n hn hD hDh (fun e => hne (Prod.ext h e))
  · simp [entry,h,(inv_pos.mpr hD).le]

variable [Fintype W]

theorem entry_col (hn : ∀ p, 0 < n p) (y : Position (W := W) n) :
    ∑ x, entry n x y ^ 2 = ∏ p, (1+((n p:ℕ):ℝ)⁻¹) := by
  rw [Fintype.sum_prod_type]
  have h (x : W) : ∑ d : Digits n, entry n (x,d) y ^ 2 =
      if x=y.1 then ∑ d : Digits n, gram n d y.2 ^ 2 else 0 := by
    by_cases h : x=y.1 <;> simp [entry,h]
  simp only [h,sum_sq n hn]
  simp

theorem pos_ball (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1))
    (x : Position (W := W) n) {L r : ℝ} (hr : 0 ≤ r) (hL : r < L) :
    (((univ : Finset (Position (W := W) n)).filter (fun y => posDist n L x y ≤ r)).card : ℝ) ≤ exp (2*r) := by
  refine (show (((univ : Finset (Position (W := W) n)).filter
      (fun y => posDist n L x y ≤ r)).card : ℝ) ≤
    (((univ : Finset (Digits n)).filter (fun y => logDist n x.2 y ≤ r)).card : ℝ) from ?_).trans
    (ball_count n hco x.2 hr)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro y hy
    have he := (mem_filter.mp hy).2
    have hh := row_eq_of_bound n he hL
    exact mem_filter.mpr ⟨mem_univ _,by simpa [posDist,hh] using he⟩
  · intro y hy z hz h
    have hy' := row_eq_of_bound n (mem_filter.mp hy).2 hL
    have hz' := row_eq_of_bound n (mem_filter.mp hz).2 hL
    exact Prod.ext (hy'.symm.trans hz') h

end
end Unity.RoughLocalized
