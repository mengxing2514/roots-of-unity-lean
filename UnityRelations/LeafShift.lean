module

public import UnityRelations.LeafShiftCompare
public import UnityRelations.LeafShiftPairs
public import UnityRelations.LeafEnergyDraw
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From shifted weights to collisions of repeated sums -/

@[expose] public section
noncomputable section
namespace Unity.LeafShift
open Unity.Correlation Unity.LeafEnergy Finset
open scoped Classical

variable {ι α G : Type*} [Fintype ι] [Fintype α] [AddCommGroup G] {t : ι → ℝ}

private def regroup (D : Type*) : ((D × D) × (D × D)) ≃ ((D × D) × (D × D)) where
  toFun p := ((p.1.1, p.2.2), (p.1.2, p.2.1))
  invFun p := ((p.1.1, p.2.1), (p.2.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def diff (u : α → ℂ) (q : ℕ) (p : (Fin q → α) × (Fin q → α)) : ℂ :=
  draw u q p.1 - draw u q p.2

private def total (u : α → ℂ) (Q : ℂ → ℝ) (q : ℕ) : ℝ :=
  ∑ p, Q (diff u q p)

/-- Subtracting two differences pairs the first positive sample with
the second negative sample when the tuples are concatenated. -/
private theorem total_double (u : α → ℂ) (Q : ℂ → ℝ) (q : ℕ) :
    (∑ p, ∑ r, Q (diff u q p - diff u q r)) = total u Q (q+q) := by
  let D := Fin q → α
  let e : (D × D) ≃ (Fin (q+q) → α) := Fin.appendEquiv q q
  rw [← Fintype.sum_prod_type (fun p : (D × D) × (D × D) =>
    Q (diff u q p.1 - diff u q p.2))]
  apply Fintype.sum_equiv ((regroup D).trans (e.prodCongr e))
  rintro ⟨⟨a,b⟩, c,d⟩
  change Q ((draw u q a - draw u q b) - (draw u q c - draw u q d)) =
    Q (draw u (q+q) (Fin.append a d) - draw u (q+q) (Fin.append b c))
  rw [draw_append, draw_append]
  congr 1
  abel

private theorem total_le (u : α → ℂ) (Q : ℂ → ℝ) (q : ℕ)
    (hn : ∀ y, 0 ≤ Q y) (hs : HasSum Q 1) :
    total u Q q ≤ (pairs (draw u q) : ℝ) := by
  rw [total, Fintype.sum_prod_type]
  exact weighted_le_pairs _ Q hn hs

private def scale (N e : ℝ) (q : ℕ) := Real.exp (-2 * (q : ℝ) * e) * N^(2*q)

private theorem scale_add (N e : ℝ) (q : ℕ) :
    scale N e (q+q) = (scale N e q)^2 := by
  unfold scale
  rw [mul_add 2 q q, pow_add, Nat.cast_add, mul_add, add_mul, Real.exp_add]
  ring

variable [IsAddTorsionFree G]

private theorem total_lower (a : ι → G) (b : ι → ℂ)
    (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {x : G} (hx : 0 < F a t x) (u : α → ℂ) {e : ℝ}
    (hu : ∀ i, prob a b t 0 0 * Real.exp (-e) ≤ prob a b t x (u i)) (r : ℕ) :
    prob a b t 0 0 * scale (Fintype.card α) e (2^r) ≤
      total u (prob a b t 0) (2^r) := by
  let Q := prob a b t 0
  let N := (Fintype.card α : ℝ)
  have hQ : 0 < Q 0 := prob_zero_pos a b ht hlt
  induction r with
  | zero =>
    rw [pow_zero]
    let P := prob a b t x
    have hsum : N * (Q 0 * Real.exp (-e)) ≤ ∑ f : Fin 1 → α, P (draw u 1 f) := by
      calc
        _ = ∑ _f : Fin 1 → α, Q 0 * Real.exp (-e) := by
          simp [sum_const, nsmul_eq_mul, N]
        _ ≤ _ := sum_le_sum fun f _ => by
          simpa [draw, P, Q] using hu (f 0)
    have hcomp := compare_mean a b ht hlt hx (draw u 1)
    rw [total, Fintype.sum_prod_type]
    apply le_of_mul_le_mul_left _ hQ
    refine le_trans ?_ hcomp
    have hN : 0 ≤ N := Nat.cast_nonneg _
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hsum 2)
    change Q 0 * (Q 0 * scale N e 1) ≤ _
    rw [scale, Nat.cast_one, show -2 * (1 : ℝ) * e = -e + -e by ring, Real.exp_add]
    exact le_of_eq (by ring)
  | succ r ih =>
    rw [pow_succ, Nat.mul_two]
    have hcomp := compare_mean a b ht hlt (origin_pos a ht hlt) (diff u (2^r))
    rw [total_double] at hcomp
    apply le_of_mul_le_mul_left _ hQ
    refine le_trans ?_ hcomp
    have hc : 0 ≤ scale N e (2^r) := by
      have hN : 0 ≤ N := Nat.cast_nonneg _
      unfold scale
      positivity
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hQ.le hc) ih 2)
    rw [scale_add]
    exact le_of_eq (by ring)

/-- A lower bound on shifted point masses forces collisions between two
independent sums, even when the empirical sample has repetitions. -/
theorem collision_lower [Nonempty α] (a : ι → G) (b : ι → ℂ)
    (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {x : G} (hx : 0 < F a t x) (u : α → ℂ) {e : ℝ}
    (hu : ∀ i, prob a b t 0 0 * Real.exp (-e) ≤ prob a b t x (u i)) (r : ℕ) :
    prob a b t 0 0 * Real.exp (-2 * (2:ℝ)^r * e) ≤ collision u (2^r) := by
  have h := (total_lower a b ht hlt hx u hu r).trans
    (total_le u _ _ (prob_nonneg a b ht 0) (prob_hasSum a b ht hlt (origin_pos a ht hlt)))
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [collision, le_div_iff₀ (by positivity)]
  simpa only [scale, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h

end Unity.LeafShift
end
