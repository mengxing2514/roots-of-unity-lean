module

public import UnityRelations.CyclotomicGram
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! The exact logarithm-of-order metric. The cardinality bound counts
roots of all possible orders, not paths in an arbitrarily large grid. -/
namespace Unity.RoughMetric

open Finset CyclotomicBox CyclotomicGram CyclotomicRank Real Polynomial
open scoped BigOperators Classical
noncomputable section

variable {P : Type*} [Fintype P] (n : P → ℕ)

def differing (x y : Digits n) : Finset P := univ.filter (fun p => x p ≠ y p)

def gapOrder (x y : Digits n) : ℕ := ∏ p ∈ differing n x y, (n p+1)

def logDist (x y : Digits n) : ℝ := ∑ p, if x p = y p then 0 else log (n p+1 : ℕ)

theorem logDist_nonneg (x y : Digits n) : 0 ≤ logDist n x y :=
  sum_nonneg (fun p _ => by split <;> positivity)

theorem logDist_eq (x y : Digits n) : logDist n x y = log (gapOrder n x y) := by
  unfold logDist gapOrder differing
  rw [Nat.cast_prod,Real.log_prod (fun p _ => by positivity),sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : x p = y p <;> simp [h]

@[instance_reducible] def pseudoMetric : PseudoMetricSpace (Digits n) where
  dist := logDist n
  dist_self := by intro x; simp [logDist]
  dist_comm := by intro x y; simp [logDist,eq_comm]
  dist_triangle := by
    intro x y z
    unfold logDist
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have hk : 0 ≤ log (n p+1:ℕ) := log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    by_cases h : x p = y p
    · simp [h]
    · by_cases hy : y p = z p
      · simp [hy,hy ▸ h]
      · rw [ite_eq_right h,ite_eq_right hy]
        split <;> linarith

theorem gram_far (hn : ∀ p, 2 ≤ n p) (x y : Digits n) :
    |gram n x y| ≤ exp (-logDist n x y / 2) := by
  rw [gram,Finset.abs_prod]
  have H : exp (-logDist n x y / 2) =
      ∏ p, exp (-(if x p = y p then 0 else log (n p+1:ℕ))/2) := by
    rw [logDist,← Real.exp_sum,← sum_neg_distrib,← sum_div]
  rw [H]
  refine prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p _ => ?_)
  by_cases h : x p = y p
  · simp [entry,h]
  · have hp : (2:ℝ) ≤ n p := by exact_mod_cast hn p
    have h1 : (0:ℝ) < n p := by linarith
    have h2 : 0 < ((n p+1:ℕ):ℝ) := by positivity
    have hh : ((n p+1:ℕ):ℝ) ≤ (n p:ℝ)^2 := by push_cast; nlinarith
    have hp' := log_le_log h2 hh
    rw [log_pow] at hp'
    have hs : -(log (n p : ℝ)) ≤ -(log ((n p+1:ℕ):ℝ))/2 := by
      simp only [Nat.cast_add,Nat.cast_one] at hp' ⊢
      norm_num at hp'
      linarith
    simpa [entry,h,abs_of_nonneg (inv_nonneg.mpr h1.le),exp_neg,exp_log h1] using exp_le_exp.mpr hs

variable [DecidableEq P]

theorem gram_off (hn : ∀ p, 0 < n p) {D : ℝ} (hD : 0 < D)
    (hDh : ∀ p, D ≤ n p) {x y : Digits n} (hne : x ≠ y) : |gram n x y| ≤ D⁻¹ := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
  rw [gram,Finset.abs_prod,← mul_prod_erase univ _ (mem_univ p)]
  have hh (q : P) : |entry n q (x q) (y q)| ≤ 1 := by
    have hnq : (1:ℝ) ≤ n q := by exact_mod_cast hn q
    by_cases h : x q = y q
    · simp [entry,h]
    · simp [entry,h,abs_of_nonneg (show 0 ≤ ((n q:ℝ)⁻¹) by positivity),
        inv_le_one_of_one_le₀ hnq]
  have hg : (∏ q ∈ univ.erase p, |entry n q (x q) (y q)|) ≤ 1 :=
    prod_le_one₀ (fun q _ => abs_nonneg _) (fun q _ => hh q)
  refine (mul_le_of_le_one_right (abs_nonneg _) hg).trans ?_
  simp [entry,hp,abs_of_nonneg (show 0 ≤ ((n p:ℝ)⁻¹) by positivity),inv_anti₀ hD (hDh p)]

omit [DecidableEq P] in
theorem power_gapOrder (x y : Digits n) :
    (PrimeCycle.value n (x-y)) ^ gapOrder n x y = 1 := by
  rw [PrimeCycle.value,← prod_pow]
  apply prod_eq_one
  intro p _
  by_cases h : x p = y p
  · simp [Pi.sub_apply,h]
  · have hm : p ∈ differing n x y := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← pow_mul]
    exact ((PrimeCycle.phase_primitive n p).pow_eq_one_iff_dvd _).mpr
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => n q + 1) hm) _)

theorem ball_count (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1))
    (x : Digits n) {r : ℝ} (_hr : 0 ≤ r) :
    (((univ : Finset (Digits n)).filter (fun y => logDist n x y ≤ r)).card : ℝ) ≤ exp (2*r) := by
  let B := univ.filter (fun y => logDist n x y ≤ r)
  let M := ⌊exp r⌋₊
  let R (k : ℕ) : Finset ℂ := (nthRoots k (1:ℂ)).toFinset
  let T : Finset ℂ := (Icc 1 M).biUnion R
  have H : B.card ≤ T.card := by
    apply card_le_card_of_injOn (fun y => PrimeCycle.value n (x-y))
    · intro y hy
      have hm : 0 < gapOrder n x y := prod_pos (fun p _ => Nat.succ_pos _)
      have H : (gapOrder n x y : ℝ) ≤ exp r := by
        have hh := (mem_filter.mp hy).2
        rw [logDist_eq] at hh
        simpa [exp_log (show (0:ℝ) < gapOrder n x y by exact_mod_cast hm)] using exp_le_exp.mpr hh
      have hr' : gapOrder n x y ≤ M := (Nat.le_floor_iff (exp_pos _).le).mpr H
      exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨hm,hr'⟩,Multiset.mem_toFinset.mpr
        ((mem_nthRoots hm).mpr (power_gapOrder n x y))⟩
    · intro y hy z hz h
      exact sub_right_injective (PrimeCycle.value_injective n hco h)
  have hT : T.card ≤ M^2 := by
    calc
      _ ≤ ∑ k ∈ Icc 1 M, (R k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ Icc 1 M, M := by
        apply sum_le_sum
        intro k hk
        exact (Multiset.toFinset_card_le (nthRoots k (1:ℂ))).trans
          ((card_nthRoots k (1:ℂ)).trans (mem_Icc.mp hk).2)
      _ ≤ _ := by
        simp [Nat.card_Icc,pow_two]
  have hM : (M : ℝ) ≤ exp r := Nat.floor_le (exp_pos _).le
  have h₁ : (B.card : ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast H.trans hT
  rw [show 2*r = r*2 by ring,exp_mul,Real.rpow_two]
  exact h₁.trans (pow_le_pow_left₀ (by positivity) hM 2)

end
end Unity.RoughMetric
