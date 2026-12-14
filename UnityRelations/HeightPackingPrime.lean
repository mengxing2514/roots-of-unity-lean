module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! The scale product needs only an elementary estimate. Counting the
multiples of p up to y bounds the logarithmic contribution of all prime
axes at once. -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real

def load (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ)-1)

private theorem multiples (p y : ℕ) (hp : 0 < p) :
    y / p ≤ ((Icc 1 y).filter (fun n => p ∣ n)).card := by
  have hi : Set.InjOn (fun n : ℕ => (n+1)*p) (↑(range (y / p)) : Set ℕ) := by
    intro a _ b _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp he)
  have hm : Set.MapsTo (fun n : ℕ => (n+1)*p) (range (y / p))
      ((Icc 1 y).filter (fun n => p ∣ n)) := by
    intro n hn
    have hle : n+1 ≤ y / p := mem_range.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos n) hp,
      (Nat.le_div_iff_mul_le hp).mp hle⟩, dvd_mul_left _ _⟩
  simpa only [card_range] using card_le_card_of_injOn _ hm hi

private theorem prime_loss {p y : ℕ} (hp : p.Prime) (hpy : p ≤ y) :
    (y : ℝ) * (Real.log p / ((p : ℝ)-1)) ≤
      4 * ((((Icc 1 y).filter (fun n => p ∣ n)).card : ℝ) * Real.log p) := by
  have hn : (1 : ℝ) ≤ ((y / p : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hpy hp.pos
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hdiv : y < (y / p + 1) * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  have hdiv' : (y : ℝ) < (((y/p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hdiv
  have hmul : (y : ℝ) ≤ 4 * ((y / p : ℕ) : ℝ) * ((p : ℝ)-1) := by
    nlinarith only [hdiv', h2, hn, mul_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg p),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (y / p)) (sub_nonneg.mpr h2)]
  have hu := mul_le_mul_of_nonneg_right hmul (Real.log_natCast_nonneg p)
  have hv := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (multiples p y hp.pos)) (Real.log_natCast_nonneg p)
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (p : ℝ)-1)]
  linarith only [hu, mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ (p : ℝ)-1)]

private theorem log_divisor_bound (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {n y : ℕ} (hn : n ∈ Icc 1 y) :
    (∑ p ∈ P, if p ∣ n then Real.log (p : ℝ) else 0) ≤ Real.log (y : ℝ) := by
  let T := P.filter fun p => p ∣ n
  have hn' : 0 < n := (mem_Icc.mp hn).1
  have sub : T ⊆ n.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr
      ⟨hp p (mem_filter.mp h).1, (mem_filter.mp h).2, hn'.ne'⟩
  have hdiv : (∏ p ∈ T, p) ∣ n :=
    (prod_dvd_prod_of_subset T n.primeFactors (fun p => p) sub).trans
      (Nat.prod_primeFactors_dvd n)
  have hpos (p) (h : p ∈ T) : 0 < (p : ℝ) := by exact_mod_cast (hp p (mem_filter.mp h).1).pos
  rw [← sum_filter, ← Real.log_prod (fun p hp => (hpos p hp).ne')]
  refine Real.log_le_log (prod_pos hpos) ?_
  have hx : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ y :=
    Nat.cast_le.mpr ((Nat.le_of_dvd hn' hdiv).trans (mem_Icc.mp hn).2)
  simpa only [Nat.cast_prod] using hx

theorem load_le {P : Finset ℕ} {y : ℕ} (hy : 1 ≤ y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hpy : ∀ p ∈ P, p ≤ y) :
    load P ≤ 4 * Real.log (y : ℝ) := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y from hy)
  apply le_of_mul_le_mul_left _ hy'
  rw [load, mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 4 * ((((Icc 1 y).filter (fun n => p ∣ n)).card : ℝ) * Real.log p) :=
      sum_le_sum fun p h => prime_loss (hp p h) (hpy p h)
    _ = 4 * ∑ n ∈ Icc 1 y, ∑ p ∈ P, if p ∣ n then Real.log (p : ℝ) else 0 := by
      rw [← mul_sum, sum_comm (s := Icc 1 y)]
      refine congrArg (fun z : ℝ => 4*z) (sum_congr rfl fun p _ => ?_)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 4 * ∑ _ ∈ Icc 1 y, Real.log (y : ℝ) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => log_divisor_bound P hp hn)
        (by norm_num)
    _ = _ := by simp [Nat.card_Icc]; ring

/-- Dropping the primality restriction would give the telescoping product
over every integer from 2 through y. -/
theorem ratio_le {y : ℕ} (hy : 1 ≤ y) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 2 ≤ p ∧ p ≤ y) :
    ∏ p ∈ P, p ≤ y * ∏ p ∈ P, (p-1) := by
  induction y generalizing P with
  | zero => omega
  | succ y ih =>
    by_cases h : y+1 ∈ P
    · have hy' := (hp _ h).1
      let T := P.erase (y+1)
      have hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ y := by
        intro p hp'
        obtain ⟨hne, hmem⟩ := mem_erase.mp hp'
        have h0 := hp p hmem
        omega
      have hbound := ih (by omega) T hT
      rw [← insert_erase h, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _),
        Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ hbound
    · by_cases y0 : y = 0
      · have hP : P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp'
          have := hp p hp'
          omega
        simp [hP, y0]
      have hT : ∀ p ∈ P, 2 ≤ p ∧ p ≤ y := by
        intro p hp'
        have h0 := hp p hp'
        have hne : p ≠ y+1 := fun he => h (he ▸ hp')
        omega
      exact (ih (by omega) P hT).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem order_le_totient {m y : ℕ} (hy : 1 ≤ y) (hp : ∀ p ∈ m.primeFactors, p ≤ y) :
    m ≤ y * m.totient := by
  have hp' (p) (h : p ∈ m.primeFactors) := (Nat.mem_primeFactors.mp h).1.two_le
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    prod_pos fun p h => by have := hp' p h; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors]
  refine (Nat.mul_le_mul_left m.totient
    (ratio_le hy m.primeFactors (fun p h => ⟨hp' p h, hp p h⟩))).trans_eq ?_
  ring

end Unity.HeightPacking
