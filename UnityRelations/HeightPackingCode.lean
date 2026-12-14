module

public import UnityRelations.HeightPackingContrast
public import UnityRelations.CyclotomicSlice
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A triangular real coordinate system on integer vectors indexed by
roots. The essential separation property is tested before rounding. -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real Unity.CyclotomicSlice

def linearSum {m : ℕ} {I : Type} [Fintype I] (e : I ≃ R m) (x : I → ℤ) : ℂ :=
  ∑ i, (x i : ℂ) * (e i : ℂ)

theorem linearSum_sub {m : ℕ} {I : Type} [Fintype I] (e : I ≃ R m) (x y : I → ℤ) :
    linearSum e (x-y) = linearSum e x - linearSum e y := by
  simp only [linearSum, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]

structure Code (m : ℕ) (b : ℝ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  e : I ≃ R m
  cardI : Fintype.card I = m
  cardJ : Fintype.card J = m.totient
  A : J → ℝ
  T : (I → ℤ) → J → ℝ
  ge : ∀ j, 1 ≤ A j
  logs : ∑ j, Real.log (A j) = (Fintype.card J : ℝ) * b
  sub : ∀ x y j, T (x-y) j = T x j - T y j
  energy : ∀ x, ∑ j, (T x j)^2 / A j ≤ ∑ i, (x i : ℝ)^2
  detect : ∀ x, (∀ j, |T x j| < 1) → (∀ j, T x j = 0) ∧ linearSum e x = 0

attribute [instance] Code.fi Code.fj

namespace Code

variable {m : ℕ} {b : ℝ}

def one : Code 1 0 where
  I := Unit
  J := Unit
  e :=
    { toFun := fun _ => ⟨1, one_pow _⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (by simpa using z.property.symm) }
  cardI := by simp
  cardJ := by simp
  A := fun _ => 1
  T := fun x u => x u
  ge := fun _ => le_rfl
  logs := by simp
  sub := by simp
  energy := by simp
  detect := by
    intro x small
    have hx (i : Unit) : x i = 0 := by
      have h : |(x i : ℝ)| < 1 := small i
      have hb : -1 < x i ∧ x i < 1 := by exact_mod_cast abs_lt.mp h
      omega
    simp [hx, linearSum]

theorem pos (C : Code m b) (j : C.J) : 0 < C.A j :=
  zero_lt_one.trans_le (C.ge j)

/-- If two integer vectors have the same rounded coordinates then their
actual complex sums are equal. -/
theorem injects (C : Code m b) (x y : C.I → ℤ)
    (he : ∀ j, ⌊C.T x j⌋ = ⌊C.T y j⌋) : linearSum C.e x = linearSum C.e y := by
  have hs (j) : |C.T (x-y) j| < 1 := by
    rw [C.sub, abs_lt]
    have hx := Int.floor_le (C.T x j)
    have hx' := Int.lt_floor_add_one (C.T x j)
    rw [he j] at hx hx'
    constructor <;> linarith only [hx, hx', Int.floor_le (C.T y j), Int.lt_floor_add_one (C.T y j)]
  exact sub_eq_zero.mp ((linearSum_sub C.e x y).symm.trans (C.detect _ hs).2)

variable {q : ℕ}

def row (C : Code m b) (x : Fin (q+1) × C.I → ℤ) (i : Fin (q+1)) : C.I → ℤ :=
  fun a => x (i,a)

def across (C : Code m b) (x : Fin (q+1) × C.I → ℤ) (a : Fin q × C.J) : ℝ :=
  contrast q (fun k => C.T (C.row x k) a.2) a.1

def stepEquiv (C : Code m b) (S : Slice m (q+1)) :
    (Fin (q+1) × C.I) ≃ R (m * (q+1)) :=
  (Equiv.prodCongr (Equiv.refl _) C.e).trans S.e

theorem step_sum (C : Code m b) (S : Slice m (q+1)) (x : Fin (q+1) × C.I → ℤ) :
    linearSum (C.stepEquiv S) x = ∑ i, S.u i * linearSum C.e (C.row x i) := by
  rw [linearSum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [linearSum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change (x (i,a) : ℂ) * (S.e (i,C.e a) : ℂ) = S.u i * ((x (i,a) : ℂ) * (C.e a : ℂ))
  rw [S.coe_e, mul_left_comm]

theorem step_detect (C : Code m b) (S : Slice m (q+1)) (hnd : ¬(q+1) ∣ m)
    (x : Fin (q+1) × C.I → ℤ) (small : ∀ j, |C.across x j| < 1) :
    (∀ j, C.across x j = 0) ∧ linearSum (C.stepEquiv S) x = 0 := by
  have hsep (u v : Fin (q+1)) (h : ∀ j, |C.T (C.row x u) j - C.T (C.row x v) j| < 1) :
      C.T (C.row x u) = C.T (C.row x v) := by
    have hz := (C.detect (C.row x u - C.row x v) (fun j => by rw [C.sub]; exact h j)).1
    exact funext fun j => sub_eq_zero.mp ((C.sub _ _ j).symm.trans (hz j))
  have all := contrast_rigid q (fun k => C.T (C.row x k)) hsep
    (fun i j => small (i,j))
  have totals (i : Fin (q+1)) :
      linearSum C.e (C.row x i) = linearSum C.e (C.row x 0) :=
    C.injects _ _ (fun j => by rw [all i 0])
  constructor
  · rintro ⟨i,j⟩
    have he : (fun k => C.T (C.row x k) j) = (fun _ : Fin (q+1) => C.T (C.row x 0) j) :=
      funext fun k => congrFun (all k 0) j
    change contrast q (fun k => C.T (C.row x k) j) i = 0
    rw [he, contrast_const]
  · have hu : ∑ i, S.u i = 0 := by
      simpa using (S.sum_coprime hnd (fun _ => 1) (fun _ => (B m).one_mem)).mpr (fun _ _ => rfl)
    rw [step_sum]
    calc
      _ = ∑ i, S.u i * linearSum C.e (C.row x 0) :=
        sum_congr rfl fun i _ => by rw [totals i]
      _ = 0 := by rw [← sum_mul, hu, zero_mul]

theorem step_energy (C : Code m b) (x : Fin (q+1) × C.I → ℤ) :
    ∑ z, (C.across x z)^2 / (scale q z.1 * C.A z.2) ≤ ∑ z, (x z : ℝ)^2 := by
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : C.J, ∑ i : Fin (q+1), (C.T (C.row x i) j)^2 / C.A j := by
      refine sum_le_sum fun j _ => ?_
      simp only [across, ← div_div, ← sum_div]
      have hv := contrast_energy q (fun i => C.T (C.row x i) j)
      apply div_le_div_of_nonneg_right _ (C.pos j).le
      refine le_trans ?_ hv.le
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => C.energy (C.row x i)

end Code

end Unity.HeightPacking
