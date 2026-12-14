module

public import UnityRelations.MergedAxesDefs
public import UnityRelations.MergedAxesMertens

@[expose] public section

/-!
# Weighted tails for lists obtained by merging

The initial prime tail is estimated by intervals [x,2x). The potential of
MomentInsertion bounds the change over the entire history. Below half the
current maximum every surviving entry is an original prime.
-/

namespace Unity.MergedAxes

open Unity.MomentInsertion Real Finset

noncomputable section

variable {a β : ℝ} {X B : List ℕ} {x : ℕ}

theorem le_peak {d : ℕ} (h : d ∈ X) : d ≤ peak X := by
  induction X with
  | nil => simp at h
  | cons p X ih =>
    change d ≤ max p (peak X)
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem prime_head {f : ℕ → ℝ} (hf : ∀ p : ℕ, 2 ≤ p → 0 ≤ f p)
    (hd : X.Nodup) (hp : ∀ p ∈ X, Nat.Prime p ∧ 3 ≤ p) (x : ℕ) :
    (X.map (fun p => if p < x then f p else 0)).sum ≤ ∑ p ∈ x.primesLE, f p := by
  rw [← List.sum_toFinset _ hd, ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p h
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨hlt.le, (hp p (List.mem_toFinset.mp hm)).1⟩
  · exact fun p h _ => hf p (Nat.mem_primesLE.mp h).2.two_le

/-- A merger never creates a new entry strictly below half the current peak.
The statement counts all occurrences in the list on the left. -/
theorem small_prime_bound (ha : 1 / 2 < a) (h : Allowed a B)
    {f : ℕ → ℝ} (hf : ∀ p : ℕ, 2 ≤ p → 0 ≤ f p)
    (hx : 2 * x ≤ peak B + 1) :
    (B.map (fun p => if p < x then f p else 0)).sum ≤ ∑ p ∈ x.primesLE, f p := by
  obtain ⟨X, hd, hp, path⟩ := h
  induction path with
  | refl => exact prime_head hf hd hp x
  | tail path step ih =>
    cases step with
    | reorder perm =>
      have hpk := perm.foldr_eq (f := max) 1
      obtain hsum := ih (by unfold peak at hx ⊢; rw [hpk]; exact hx)
      exact (perm.map (fun p => if p < x then f p else 0)).sum_eq.symm.le.trans hsum
    | delete d T =>
      have hd2 := Allowed.axes (a := a) ⟨X, hd, hp, path⟩ ha d (by simp)
      have hsum := ih (hx.trans (Nat.add_le_add_right (le_max_right d _) 1))
      simp only [List.map_cons, List.sum_cons] at hsum
      exact le_trans (le_add_of_nonneg_left
        (show 0 ≤ if d < x then f d else 0 by split; exact hf d hd2; exact le_rfl)) hsum
    | merge p q r T hpq hq hu hl =>
      have hqpos : 0 < (q : ℝ) := by exact_mod_cast ((peak_pos T).trans hq)
      have hqr : q ≤ 2 * r := by
        have hqr' : (q : ℝ) ≤ 2 * r := by nlinarith
        exact_mod_cast hqr'
      have hpeak : peak (r :: T) ≤ q := max_le hu hq
      have hxr : x ≤ r := by omega
      have hsum := ih (show 2 * x ≤ max p (max q (peak T)) + 1 by omega)
      simp only [List.map_cons, List.sum_cons, ite_eq_right (not_lt.mpr hxr),
        ite_eq_right (not_lt.mpr (hxr.trans hu)),
        ite_eq_right (not_lt.mpr ((hxr.trans hu).trans hpq)), zero_add] at hsum ⊢
      exact hsum

theorem weight_twice (β : ℝ) (x : ℕ) :
    weight β (2 * x) = (2 : ℝ) ^ (-β) * weight β x := by
  unfold weight
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]

private theorem next_block (hβ : 0 ≤ β) (hx : 1 ≤ x)
    (hp : ∀ p ∈ X, Nat.Prime p ∧ 3 ≤ p) :
    log (2 * x) * mass β x X ≤
      2 * weight β x * (X.map (fun p => if p < 2 * x then log (p : ℝ) else 0)).sum +
      log (2 * (↑(2 * x) : ℝ)) * mass β (2 * x) X := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have he := half_le_log_twice hx
  have hw := weight_nonneg β x
  have hlog : log (2 * x) ≤ log (2 * (↑(2 * x) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact Real.log_le_log (by linarith) (by linarith)
  unfold mass
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_add]
  refine List.sum_le_sum fun p hpm => ?_
  have hpr := (hp p hpm).1
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hp0 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ p)
  have hh : 0 ≤ 2 * weight β x * (if p < 2 * x then log (p : ℝ) else 0) :=
    mul_nonneg (by positivity) (by split; exact hp0; exact le_rfl)
  by_cases hpx : 2 * x ≤ p
  · rw [ite_eq_left (show x ≤ p by omega), ite_eq_left hpx]
    exact (mul_le_mul_of_nonneg_right hlog (weight_nonneg β p)).trans
      (le_add_of_nonneg_left hh)
  · rw [ite_eq_right hpx, mul_zero, add_zero]
    by_cases hxp : x ≤ p
    · rw [ite_eq_left hxp, ite_eq_left (show p < 2 * x by omega)]
      have h2x : 2 * (x : ℝ) ≤ (p : ℝ) * p := by
        exact_mod_cast Nat.mul_le_mul hpr.two_le hxp
      have hlogp := Real.log_le_log (by linarith) h2x
      rw [Real.log_mul (x := (p : ℝ)) (y := (p : ℝ)) (by linarith) (by linarith)] at hlogp
      have hwp := weight_decreasing hβ hx hxp
      linarith only [mul_le_mul_of_nonneg_right hlogp (weight_nonneg β p),
        mul_le_mul_of_nonneg_left hwp hp0]
    · rw [ite_eq_right hxp, mul_zero]
      exact hh

private theorem prime_tail (hβ : 0 ≤ β) {C : ℝ} (hc : 0 ≤ C)
    (hc' : 4 * log 4 + 2 * (2 : ℝ) ^ (-β) * C ≤ C)
    (hd : X.Nodup) (hp : ∀ p ∈ X, Nat.Prime p ∧ 3 ≤ p) (hx : 1 ≤ x) :
    log (2 * x) * mass β x X ≤ C * x * weight β x := by
  suffices ∀ t y : ℕ, 1 ≤ y → peak X < y + t →
      log (2 * y) * mass β y X ≤ C * y * weight β y from
    this (peak X) x hx (by omega)
  intro t
  induction t with
  | zero =>
    intro y hy hmax
    have hzero : mass β y X = 0 := by
      have hh : X.map (fun d => if y ≤ d then weight β d else 0) =
          X.map (fun _ => (0 : ℝ)) := by
        apply List.map_congr_left
        intro d hd'
        have hl := le_peak hd'
        exact ite_eq_right (by omega)
      rw [mass, hh, List.sum_map_zero]
    rw [hzero, mul_zero]
    exact mul_nonneg (by positivity) (weight_nonneg _ _)
  | succ t ih =>
    intro y hy hmax
    have hnext := ih (2 * y) (by omega) (by omega)
    have hhead := (prime_head (f := fun p => log (p : ℝ))
      (fun p hp' => Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
      hd hp (2 * y)).trans (prime_log_head (2 * y))
    refine (next_block hβ hy hp).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hhead
      (mul_nonneg (by norm_num) (weight_nonneg β y))) hnext).trans ?_
    rw [weight_twice, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg y)) (weight_nonneg β y)]

/-- Uniform tail mass above each positive threshold, counting repetitions. -/
theorem exists_mass_bound (ha : 1 / 2 < a) (ha' : a < 1) :
    ∃ β C : ℝ, 1 < β ∧ 0 < C ∧
      ∀ B : List ℕ, Allowed a B → ∀ x : ℕ, 1 ≤ x →
        log (2 * x) * mass β x B ≤ C * x * weight β x := by
  obtain ⟨β, hβ, hpath⟩ := ten ha ha'
  have hρ : (2 : ℝ) ^ (-β) < 2⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hden : 0 < 1 - 2 * (2 : ℝ) ^ (-β) := by linarith
  let C := 4 * log 4 / (1 - 2 * (2 : ℝ) ^ (-β))
  have h4 : 0 < log 4 := Real.log_pos (by norm_num)
  have hc : 0 < C := div_pos (by positivity) hden
  have hc' : 4 * log 4 + 2 * (2 : ℝ) ^ (-β) * C ≤ C := by
    have he : C * (1 - 2 * (2 : ℝ) ^ (-β)) = 4 * log 4 :=
      div_mul_cancel₀ _ hden.ne'
    linarith only [he]
  refine ⟨β, C + 2, hβ, by linarith, ?_⟩
  rintro B ⟨X, hd, hp, path⟩ x hx
  have hlog : 0 ≤ log (2 * x) := by linarith only [half_le_log_twice hx]
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have h₁ := prime_tail (by linarith : 0 ≤ β) hc.le hc' hd hp hx
  have h₂ := mul_le_mul_of_nonneg_left (hpath x X B hx path) hlog
  have h₃ := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (x : ℝ))) (weight_nonneg β x)
  linarith only [h₁, h₂, h₃, weight_nonneg β x]

end

end Unity.MergedAxes
