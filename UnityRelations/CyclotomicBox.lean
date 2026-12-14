module

public import UnityRelations.BoxPacking
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Explicit orthogonal coordinates for products of prime root cycles.
There is no appeal to a Smith normal form, a Voronoi tessellation, or
linear-disjointness of cyclotomic fields in the packing argument. -/

namespace Unity.CyclotomicBox

open Finset Real
open scoped BigOperators RealInnerProductSpace
noncomputable section

def width {n : ℕ} (i : Fin n) : ℝ := sqrt (((i : ℝ) + 1) / ((i : ℝ) + 2))

theorem width_pos {n : ℕ} (i : Fin n) : 0 < width i := by unfold width; positivity

theorem width_sq {n : ℕ} (i : Fin n) :
    width i ^ 2 = ((i : ℝ) + 1) / ((i : ℝ) + 2) := by unfold width; rw [sq_sqrt (by positivity)]

theorem width_le {n : ℕ} (i : Fin n) : width i ≤ 1 := by
  unfold width
  calc
    _ ≤ sqrt (1 : ℝ) := sqrt_le_sqrt ((div_le_one (by positivity)).mpr (by linarith))
    _ = _ := sqrt_one

/-- Triangular orthonormal coordinates: the zero digit is the omitted
column, and the diagonal is at the (i+1)-st column. -/
def row {n : ℕ} (i : Fin n) (t : Fin (n + 1)) : ℝ :=
  if t < i.succ then -width i / ((i : ℝ) + 1)
  else if t = i.succ then width i else 0

@[simp] theorem row_diag {n : ℕ} (i : Fin n) : row i i.succ = width i := by simp [row]

@[simp] theorem row_zero_digit {n : ℕ} (i : Fin n) :
    row i 0 = -width i / ((i : ℝ) + 1) := by
  have h : (0 : Fin (n + 1)) < i.succ := by
    change 0 < i.val + 1
    omega
  simp [row, h]

@[simp] theorem row_above {n : ℕ} {i j : Fin n} (h : i < j) : row i j.succ = 0 := by
  have hij : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr h
  simp [row, hij.not_gt, hij.ne']

private theorem sum_rowFn {n : ℕ} (i : Fin n) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ t : Fin (n + 1), f (row i t)) =
      ((i : ℝ) + 1) * f (-width i / ((i : ℝ) + 1)) + f (width i) := by
  classical
  have hs : univ.filter (fun t : Fin (n + 1) => t < i.succ) = Iio i.succ := by ext t; simp
  have he : univ.filter (fun t : Fin (n + 1) => t = i.succ) = {i.succ} := by ext t; simp
  have h : ∀ t : Fin (n + 1), f (row i t) =
      (if t < i.succ then f (-width i / ((i : ℝ) + 1)) else 0) +
      (if t = i.succ then f (width i) else 0) := by
    intro t
    by_cases hl : t < i.succ
    · simp [row, hl, hl.ne]
    · by_cases hl' : t = i.succ <;> simp [row, hl, hl', hf]
  rw [sum_congr rfl (fun t _ => h t), sum_add_distrib, ← sum_filter, ← sum_filter, hs, he]
  simp [sum_const, nsmul_eq_mul]

theorem row_sum {n : ℕ} (i : Fin n) : ∑ t, row i t = 0 := by
  change (∑ t, id (row i t)) = 0
  rw [sum_rowFn i id rfl]
  dsimp
  field_simp
  ring

theorem row_sq_sum {n : ℕ} (i : Fin n) : ∑ t, row i t ^ 2 = 1 := by
  rw [sum_rowFn i (fun x => x^2) (by norm_num)]
  have hw := width_sq i
  have h₁ : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  change ((i : ℝ) + 1) * (-width i / ((i : ℝ) + 1)) ^ 2 + width i ^ 2 = 1
  rw [div_pow, neg_sq, hw]
  field_simp
  ring

theorem row_inner {n : ℕ} (i j : Fin n) :
    ∑ t, row i t * row j t = if i = j then 1 else 0 := by
  have hlt {i j : Fin n} (h : i < j) : ∑ t, row i t * row j t = 0 := by
    have hij : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr h
    have he (t : Fin (n + 1)) : row i t * row j t = row i t * (-width j / ((j : ℝ) + 1)) := by
      by_cases hl : t < j.succ
      · simp [row, hl]
      · have hgt : i.succ < t := hij.trans_le (le_of_not_gt hl)
        simp [row, hgt.not_gt, hgt.ne']
    simp_rw [he, ← sum_mul, row_sum, zero_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [h.ne] using hlt h
  · simpa [pow_two] using row_sq_sum i
  · simp only [h.ne', ite_false]
    simpa only [mul_comm] using hlt h

private theorem width_prod_sq (n : ℕ) :
    (∏ i : Fin n, width i ^ 2) = 1 / ((n : ℝ) + 1) := by
  simp_rw [width_sq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ] at *
    rw [ih]
    have h₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h₂ : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    ring

theorem width_log_sum (n : ℕ) :
    ∑ i : Fin n, log (width i) = -log ((n : ℝ) + 1) / 2 := by
  have h := congrArg log (width_prod_sq n)
  rw [log_prod (fun i _ => pow_ne_zero 2 (width_pos i).ne'), log_div one_ne_zero (by positivity),
    log_one, zero_sub] at h
  simp only [log_pow, Nat.cast_ofNat, ← mul_sum] at h
  linarith

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

/-- Full digit indices and shortened tensor-basis indices. -/
abbrev Digits := ∀ p : P, Fin (n p + 1)
abbrev BasisDigits := ∀ p : P, Fin (n p)

def tensorWidth (a : BasisDigits n) : ℝ := ∏ p, width (a p)
def tensorRow (a : BasisDigits n) (t : Digits n) : ℝ := ∏ p, row (a p) (t p)
def tensorVect (a : BasisDigits n) : EuclideanSpace ℝ (Digits n) :=
  WithLp.toLp 2 (tensorRow n a)

omit [DecidableEq P] in
theorem tensorWidth_pos (a : BasisDigits n) : 0 < tensorWidth n a :=
  prod_pos fun p _ => width_pos (a p)

omit [DecidableEq P] in
theorem tensorWidth_le (a : BasisDigits n) : tensorWidth n a ≤ 1 :=
  prod_le_one₀ (fun p _ => (width_pos (a p)).le) fun p _ => width_le (a p)

theorem tensor_orthonormal : Orthonormal ℝ (tensorVect n) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  simp only [tensorVect, PiLp.inner_apply, RCLike.inner_apply', conj_trivial,
    tensorRow]
  have heq : (∑ t : Digits n, (∏ p, row (a p) (t p)) * ∏ p, row (b p) (t p)) =
      ∏ p, ∑ t, row (a p) t * row (b p) t := by
    rw [Fintype.prod_sum (fun p t => row (a p) t * row (b p) t)]
    exact sum_congr rfl fun _ _ => prod_mul_distrib.symm
  change (∑ t : Digits n, (∏ p, row (a p) (t p)) * ∏ p, row (b p) (t p)) = _
  rw [heq]
  simp_rw [row_inner]
  by_cases hab : a = b
  · subst b
    simp
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hab
    rw [ite_eq_right hab]
    exact prod_eq_zero (mem_univ p) (by simp [hp])

/-- On one axis the omitted column is minus the sum of all the other columns. -/
def digitCoeff {l : ℕ} (t : Fin (l + 1)) (b : Fin l) : ℤ :=
  if t = 0 then -1 else if t = b.succ then 1 else 0

private theorem row_expand {l : ℕ} (a : Fin l) (t : Fin (l + 1)) :
    row a t = ∑ b : Fin l, (digitCoeff t b : ℝ) * row a b.succ := by
  refine Fin.cases ?_ (fun b => ?_) t
  · have hs := row_sum a
    rw [Fin.sum_univ_succ] at hs
    simp only [digitCoeff, ite_true, Int.cast_neg, Int.cast_one, neg_one_mul, sum_neg_distrib]
    linarith
  · classical simp [digitCoeff, Fin.succ_ne_zero, Fin.succ_inj, apply_ite]

def short (b : BasisDigits n) : Digits n := fun p => (b p).succ

def coeff (t : Digits n) (b : BasisDigits n) : ℤ := ∏ p, digitCoeff (t p) (b p)

def canonical (c : Digits n → ℤ) (b : BasisDigits n) : ℤ :=
  ∑ t, c t * coeff n t b

def center (c : Digits n → ℤ) : EuclideanSpace ℝ (BasisDigits n) :=
  WithLp.toLp 2 (fun a => ∑ t, (c t : ℝ) * tensorRow n a t)

private theorem tensor_expand (a : BasisDigits n) (t : Digits n) :
    tensorRow n a t = ∑ b, (coeff n t b : ℝ) * tensorRow n a (short n b) := by
  classical
  simp only [tensorRow, coeff, short, Int.cast_prod]
  calc
    _ = ∏ p, ∑ b, (digitCoeff (t p) b : ℝ) * row (a p) b.succ :=
      prod_congr rfl fun p _ => row_expand (a p) (t p)
    _ = _ := by
      rw [Fintype.prod_sum (fun p b => (digitCoeff (t p) b : ℝ) * row (a p) b.succ)]
      exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem center_expand (c : Digits n → ℤ) (a : BasisDigits n) :
    center n c a = ∑ b, (canonical n c b : ℝ) * tensorRow n a (short n b) := by
  simp only [center, WithLp.ofLp_toLp]
  have h : (∑ t, (c t : ℝ) * tensorRow n a t) =
      ∑ t, (c t : ℝ) * ∑ b, (coeff n t b : ℝ) * tensorRow n a (short n b) := by
    exact sum_congr rfl fun t _ => congrArg ((c t : ℝ) * ·) (tensor_expand n a t)
  rw [h]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [canonical, Int.cast_sum, Int.cast_mul, sum_mul]

theorem center_sq_le (c : Digits n → ℤ) : ‖center n c‖ ^ 2 ≤ ∑ t, (c t : ℝ) ^ 2 := by
  classical
  let x : EuclideanSpace ℝ (Digits n) := WithLp.toLp 2 (fun t => (c t : ℝ))
  have hb := (tensor_orthonormal n).sum_inner_products_le (s := univ) x
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply',
    conj_trivial, Real.norm_eq_abs, sq_abs, x, tensorVect, center, mul_comm] at hb ⊢
  exact hb

theorem center_norm_le {H : ℕ} (c : Digits n → ℤ) (hc : ∀ t, |c t| ≤ H) :
    ‖center n c‖ ≤ (H : ℝ) * sqrt (Fintype.card (Digits n)) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ t, (c t : ℝ) ^ 2 := center_sq_le n c
    _ ≤ ∑ _t : Digits n, (H : ℝ) ^ 2 := by
      apply sum_le_sum
      intro t _
      rw [← sq_abs (c t : ℝ)]
      apply (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg H)).mpr
      exact_mod_cast (hc t)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem separated {c e : Digits n → ℤ}
    (h : canonical n c ≠ canonical n e) :
    ∃ a, tensorWidth n a ≤ |center n c a - center n e a| := by
  classical
  let S := univ.filter (fun a => canonical n c a ≠ canonical n e a)
  let rank (a : BasisDigits n) : ℕ := ∑ p, (a p).val
  have hs : S.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    exact ⟨a, by simp [S, ha]⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image S rank hs
  have ha' : canonical n c a ≠ canonical n e a := (mem_filter.mp ha).2
  have hz (b : BasisDigits n) (hb : b ≠ a) :
      ((canonical n c b : ℝ) - canonical n e b) * tensorRow n a (short n b) = 0 := by
    by_cases heq : canonical n c b = canonical n e b
    · simp [heq]
    by_cases hsub : ∀ p, b p ≤ a p
    · exfalso
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hb
      have hl : rank b < rank a := by
        apply sum_lt_sum
        · intro q _
          exact hsub q
        · exact ⟨p, mem_univ _, lt_of_le_of_ne (hsub p) (fun hv => hp (Fin.ext hv))⟩
      exact (not_lt_of_ge (hmin b (by simp [S, heq]))) hl
    · obtain ⟨p, hp⟩ := not_forall.mp hsub
      have hp' : a p < b p := lt_of_not_ge hp
      rw [tensorRow, prod_eq_zero (mem_univ p) (row_above hp'), mul_zero]
  refine ⟨a, ?_⟩
  rw [center_expand, center_expand, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [sum_eq_single a (fun b _ hb => hz b hb) (by simp)]
  simp only [tensorRow, short, row_diag]
  change tensorWidth n a ≤ |((canonical n c a : ℝ) - canonical n e a) * tensorWidth n a|
  rw [abs_mul, abs_of_pos (tensorWidth_pos n a)]
  have hm : (1 : ℝ) ≤ |(canonical n c a : ℝ) - canonical n e a| := by
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr ha'))
  exact le_mul_of_one_le_left (tensorWidth_pos n a).le hm


/-- Summing the logarithms of the box widths gives the logarithm
of the required primitive cyclotomic covolume, with its exact constant. -/
theorem tensor_log_width (hn : ∀ p, 0 < n p) :
    ∑ a : BasisDigits n, log (tensorWidth n a) =
      -(Fintype.card (BasisDigits n) : ℝ) *
        (∑ p, log ((n p : ℝ) + 1) / (n p : ℝ)) / 2 := by
  classical
  have hv (a : BasisDigits n) : log (tensorWidth n a) = ∑ p, log (width (a p)) := by
    exact log_prod (fun p _ => (width_pos (a p)).ne')
  let d := (Fintype.card (BasisDigits n) : ℝ)
  have hcard (p : P) : (n p : ℝ) * ∏ q ∈ univ.erase p, (n q : ℝ) = d := by
    dsimp [d]
    simp only [BasisDigits, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    exact mul_prod_erase univ (fun q => (n q : ℝ)) (mem_univ p)
  have hsum (p : P) : (∑ a : BasisDigits n, log (width (a p))) =
      -d * (log ((n p : ℝ) + 1) / (n p : ℝ)) / 2 := by
    have hC (b : Fin (n p)) :
        ((univ.filter (fun a : BasisDigits n => a p = b)).card : ℝ) =
          ∏ q ∈ univ.erase p, (n q : ℝ) := by
      exact_mod_cast (show (univ.filter (fun a : BasisDigits n => a p = b)).card =
          ∏ q ∈ univ.erase p, n q from by
        simpa using Fintype.card_filter_piFinset_eq_of_mem
          (fun q : P => (univ : Finset (Fin (n q)))) p (mem_univ b))
    have hE (b : Fin (n p)) :
        (∑ a : BasisDigits n with a p = b, log (width (a p))) =
          (∏ q ∈ univ.erase p, (n q : ℝ)) * log (width b) := by
      calc
        _ = ∑ _a : BasisDigits n with _a p = b, log (width b) := by
          apply sum_congr rfl
          intro a ha
          rw [(mem_filter.mp ha).2]
        _ = _ := by simp only [sum_const, nsmul_eq_mul, hC]
    calc
      (∑ a : BasisDigits n, log (width (a p))) =
          ∑ b : Fin (n p), ∑ a : BasisDigits n with a p = b, log (width (a p)) := by
        symm
        apply sum_fiberwise_of_maps_to
        simp
      _ = (∏ q ∈ univ.erase p, (n q : ℝ)) * ∑ b : Fin (n p), log (width b) := by
        simp only [hE, mul_sum]
      _ = _ := by
        rw [width_log_sum, ← hcard p]
        have hp : (n p : ℝ) ≠ 0 := by exact_mod_cast (hn p).ne'
        field_simp
  simp_rw [hv]
  rw [sum_comm]
  simp_rw [hsum]
  rw [← sum_div, ← mul_sum]


def packingConstant (H : ℕ) : ℝ := 2 * Real.pi * exp 1 * ((H : ℝ) + 1) ^ 2

theorem packingConstant_pos (H : ℕ) : 0 < packingConstant H := by
  unfold packingConstant
  positivity

/-- The full finite packing inequality, for any collection of source
arrays whose images in the explicit integral tensor basis are distinct. -/
theorem card_packing {X : Type*} [Fintype X] [Nonempty X]
    (hn : ∀ p, 0 < n p) {k H : ℕ} (hk : 0 < k)
    (hd : Fintype.card (BasisDigits n) = 2 * k)
    (c : X → Digits n → ℤ) (hc : ∀ x t, |c x t| ≤ (H : ℤ))
    (hi : Function.Injective (fun x => canonical n (c x))) :
    2 * log (Fintype.card X) ≤
      (Fintype.card (BasisDigits n) : ℝ) *
        ((∑ p, log ((n p : ℝ) + 1) / (n p : ℝ)) +
          log (packingConstant H *
            ((Fintype.card (Digits n) : ℝ) / Fintype.card (BasisDigits n)))) := by
  classical
  let d := Fintype.card (BasisDigits n)
  let m := Fintype.card (Digits n)
  have hr : (((H : ℝ) + 1) * sqrt (m : ℝ)) ≥ 0 := by positivity
  have hdm : d ≤ m := Fintype.card_le_of_injective (short n) (by
    intro a b hab
    funext p
    exact Fin.succ_injective _ (congrFun hab p))
  have hrange : (H : ℝ) * sqrt m + sqrt d / 2 ≤ ((H : ℝ) + 1) * sqrt m := by
    have hle := sqrt_le_sqrt (show (d : ℝ) ≤ m by exact_mod_cast hdm)
    linarith [sqrt_nonneg (m : ℝ)]
  have hp := BoxPacking.packing (tensorWidth_pos n) (tensorWidth_le n)
    (fun x => center n (c x)) (fun x => center_norm_le n (c x) (hc x))
    (fun x y hxy => separated n (fun he => hxy (hi he)))
  have hmp := ENNReal.toReal_mono
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (BasisDigits n))
      (((H : ℝ) + 1) * sqrt m)).measure_lt_top (μ := MeasureTheory.volume)).ne
    (MeasureTheory.measure_mono (μ := MeasureTheory.volume)
      (Metric.closedBall_subset_closedBall hrange : Metric.closedBall
        (0 : EuclideanSpace ℝ (BasisDigits n)) ((H : ℝ) * sqrt m + sqrt d / 2) ⊆
        Metric.closedBall 0 (((H : ℝ) + 1) * sqrt m)))
  have h := hp.trans (hmp.trans (BoxPacking.ballVolume_even hk hd _ hr))
  have hd' : (d : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase : Real.pi * exp 1 * ((((H : ℝ) + 1) * sqrt (m : ℝ)) ^ 2 / (k : ℝ)) =
      packingConstant H * ((m : ℝ) / d) := by
    rw [packingConstant, mul_pow, sq_sqrt (by positivity), hd']
    field_simp
  rw [hbase] at h
  have hc' : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (Fintype.card_pos (α := X))
  have hw : 0 < ∏ a : BasisDigits n, tensorWidth n a :=
    prod_pos fun a _ => tensorWidth_pos n a
  have hl := log_le_log (mul_pos hc' hw) h
  rw [log_mul hc'.ne' hw.ne', log_prod (fun a _ => (tensorWidth_pos n a).ne'),
    tensor_log_width n hn, log_pow] at hl
  change log (Fintype.card X) +
    (-(d : ℝ) * (∑ p, log ((n p : ℝ) + 1) / (n p : ℝ)) / 2) ≤
      (k : ℝ) * log (packingConstant H * ((m : ℝ) / d)) at hl
  change 2 * log (Fintype.card X) ≤ (d : ℝ) *
    ((∑ p, log ((n p : ℝ) + 1) / (n p : ℝ)) +
      log (packingConstant H * ((m : ℝ) / d)))
  rw [hd'] at hl ⊢
  linarith

end
end Unity.CyclotomicBox
