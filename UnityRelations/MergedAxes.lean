module

public import UnityRelations.MergedAxesMass

@[expose] public section

/-!
# Uniform estimates for the moment induction

The small entries cost at most the corresponding sum over primes. For the
remaining entries the weighted tail at half the current maximum suffices.
The same tail at one controls the exponentially small error term.
-/

namespace Unity.MergedAxes

open Unity.MomentInsertion Real Finset

noncomputable section

variable {a β C J : ℝ} {B : List ℕ} {x : ℕ}

private theorem split_bound (ha : 1 / 2 < a) (hB : Allowed a B)
    (hβ : 0 ≤ β) (hJ : (2 : ℝ) ^ (-β) * J = C)
    (hx : 1 ≤ x) (hx₁ : peak B ≤ 2 * x) (hx₂ : 2 * x ≤ peak B + 1)
    (hmass : log (2 * x) * mass β x B ≤ C * x * weight β x)
    ⦃f : ℕ → ℝ⦄ (hf : ∀ d : ℕ, 2 ≤ d → 0 ≤ f d)
    {K : ℝ} (hK : 0 ≤ K) (hhigh : ∀ d ∈ B, x ≤ d → f d ≤ K * log (2 * x)) :
    (B.map f).sum ≤ (∑ p ∈ x.primesLE, f p) + K * J * x := by
  let W := weight β (2 * x)
  let low := fun d => if d < x then f d else 0
  have hW : 0 < W := by
    have hp : 0 < (↑(2 * x) : ℝ) := by exact_mod_cast (show 0 < 2 * x by omega)
    exact Real.rpow_pos_of_pos hp _
  have hlog : 0 ≤ log (2 * x) := by linarith only [half_le_log_twice hx]
  have heach (d) (hd : d ∈ B) :
      W * f d ≤ W * low d + K * log (2 * x) * (if x ≤ d then weight β d else 0) := by
    by_cases hdx : d < x
    · simp only [low, ite_eq_left hdx, ite_eq_right (not_le.mpr hdx), mul_zero, add_zero,
        le_refl]
    · have hxd := le_of_not_gt hdx
      simp only [low, ite_eq_right hdx, ite_eq_left hxd, mul_zero, zero_add]
      have hw : W ≤ weight β d :=
        weight_decreasing hβ (hx.trans hxd) ((le_peak hd).trans hx₁)
      exact (mul_le_mul_of_nonneg_left (hhigh d hd hxd) hW.le).trans
        ((mul_comm W _).le.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hK hlog)))
  have hsum := List.sum_le_sum heach
  rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_left,
    List.sum_map_mul_left] at hsum
  have hsmall := small_prime_bound ha hB hf hx₂
  have hlarge := mul_le_mul_of_nonneg_left hmass hK
  rw [← mul_assoc] at hlarge
  have hWJ : W * J = C * weight β x := by
    dsimp only [W]
    rw [weight_twice, ← hJ]
    ring
  apply le_of_mul_le_mul_left _ hW
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hsmall hW.le) hlarge).trans ?_)
  rw [mul_add]
  exact le_of_eq (by
    rw [show W * (K * J * x) = K * (W * J) * x by ring, hWJ]
    ring)

private theorem log_prod_eq (h : ∀ d ∈ B, 2 ≤ d) :
    log (B.prod : ℝ) = (B.map fun d : ℕ => log (d : ℝ)).sum := by
  have hn : ∀ x ∈ B.map (Nat.cast : ℕ → ℝ), x ≠ 0 := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (show d ≠ 0 by have := h d hd; omega)
  rw [Nat.cast_list_prod, Real.log_list_prod hn, List.map_map]
  rfl

private def ratio (B : List ℕ) : ℝ :=
  (B.prod : ℝ) / ((B.map (fun b : ℕ => (b - 1 : ℕ))).prod : ℝ)

private def ratioTerm (d : ℕ) : ℝ := log ((d : ℝ) / (d - 1))

private theorem ratio_log (h : ∀ d ∈ B, 2 ≤ d) :
    0 < ratio B ∧ log (ratio B) = (B.map ratioTerm).sum := by
  induction B with
  | nil => simp [ratio]
  | cons d B ih =>
    have hd := h d (by simp)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdpos : 0 < (d : ℝ) / (d - 1) := div_pos (by linarith) (by linarith)
    obtain ⟨hr, heq⟩ := ih (fun b hb => h b (by simp [hb]))
    have hsplit : ratio (d :: B) = (d : ℝ) / (d - 1) * ratio B := by
      simp only [ratio, List.prod_cons, List.map_cons, Nat.cast_mul,
        Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      rw [mul_div_mul_comm]
    rw [hsplit, Real.log_mul hdpos.ne' hr.ne', heq]
    exact ⟨mul_pos hdpos hr, rfl⟩

private theorem ratio_nonneg (d : ℕ) (hd : 2 ≤ d) : 0 ≤ ratioTerm d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.log_nonneg ((le_div_iff₀ (by linarith : (0 : ℝ) < d - 1)).2 (by linarith))

private theorem ratio_upper (hx : 1 ≤ x) {d : ℕ} (hd : 2 ≤ d) (hxd : x ≤ d) :
    ratioTerm d ≤ (4 / (x : ℝ)) * log (2 * x) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hxd' : (x : ℝ) ≤ d := by exact_mod_cast hxd
  have hden : (0 : ℝ) < d - 1 := by linarith
  calc
    ratioTerm d ≤ (d : ℝ) / (d - 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hden)
    _ = 1 / ((d : ℝ) - 1) := by field_simp; ring
    _ ≤ 2 / (x : ℝ) := (div_le_div_iff₀ hden hx').2 (by linarith)
    _ = 4 / (x : ℝ) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (half_le_log_twice hx) (by positivity)

private theorem error_bound {A : ℝ} (hβ : 0 ≤ β) (hC : 0 < C)
    (hA : 20 * (β + 2 * C) ≤ A) (haxes : ∀ b ∈ B, 2 ≤ b)
    (hmass : log (2 * (↑(1 : ℕ) : ℝ)) * mass β 1 B ≤ C * (↑(1 : ℕ) : ℝ) * weight β 1) :
    (B.map fun b : ℕ => Real.exp (-A * (b : ℝ) / 20)).sum ≤ 1 := by
  have hmass' : log 2 * mass β 1 B ≤ C := by simpa [weight] using hmass
  have hW : mass β 1 B ≤ 2 * C := by
    by_cases h : 0 ≤ mass β 1 B
    · linarith only [hmass', mul_le_mul_of_nonneg_right half_le_log_two h]
    · linarith
  have hpt (b) (hb : b ∈ B) :
      Real.exp (-A * b / 20) ≤
        Real.exp (-(2 * C)) * (if 1 ≤ b then weight β b else 0) := by
    have hb1 : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (haxes b hb)
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hb0 : (0 : ℝ) < b := by linarith
    rw [ite_eq_left hb1, weight, Real.rpow_def_of_pos hb0,
      ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hA hb0.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb0) hβ,
      mul_le_mul_of_nonneg_left hb' hC.le, hβ]
  have hsum := List.sum_le_sum hpt
  rw [List.sum_map_mul_left] at hsum
  refine hsum.trans ?_
  have hh : mass β 1 B ≤ Real.exp (2 * C) := by linarith only [hW, Real.add_one_le_exp (2 * C)]
  exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- One pair of constants works for every allowed history. The estimate is
also valid for the empty list, whose peak is one. -/
theorem estimates (ha : 1 / 2 < a) (ha' : a < 1) :
    ∃ D A : ℝ, 1 ≤ D ∧ 1000 * (D + 1) ≤ A ∧
      ∀ B : List ℕ, Allowed a B → ∀ q : ℕ, peak B ≤ q →
        Real.log (B.prod : ℝ) ≤ D * q ∧
        (B.prod : ℝ) / ((B.map (fun b : ℕ => (b - 1 : ℕ))).prod : ℝ) ≤
          D * Real.log (2 * q) ∧
        (B.map fun b : ℕ => Real.exp (-A * (b : ℝ) / 20)).sum ≤ 1 := by
  obtain ⟨β, C, hβ, hC, hm⟩ := exists_mass_bound ha ha'
  have hβ₀ : 0 < β := by linarith
  have hρ : 0 < (2 : ℝ) ^ (-β) := by positivity
  let J := C / ((2 : ℝ) ^ (-β))
  have hJ : 0 < J := div_pos hC hρ
  have hJ' : (2 : ℝ) ^ (-β) * J = C := mul_div_cancel₀ C hρ.ne'
  let D := 1 + log 4 + J + Real.exp (1 + 4 * J) * 20
  have h4 : 0 < log 4 := Real.log_pos (by norm_num)
  have he := Real.exp_pos (1 + 4 * J)
  have hD : 1 ≤ D := by unfold D; linarith only [h4, hJ, he]
  have hD₀ : 0 ≤ D := by linarith
  let A := 1000 * (D + 1) + 20 * (β + 2 * C)
  have hA : 1000 * (D + 1) ≤ A := le_add_of_nonneg_right (by positivity)
  have hA' : 20 * (β + 2 * C) ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨D, A, hD, hA, ?_⟩
  intro B hB q hq
  let x := (peak B + 1) / 2
  have hp := peak_pos B
  have hx : 1 ≤ x := by unfold x; omega
  have hx₁ : peak B ≤ 2 * x := by unfold x; omega
  have hx₂ : 2 * x ≤ peak B + 1 := by unfold x; omega
  have hxq : (x : ℝ) ≤ q := by exact_mod_cast (show x ≤ q by omega)
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have haxes := hB.axes ha
  have hu := split_bound ha hB hβ₀.le hJ' hx hx₁ hx₂ (hm B hB x hx)
  refine ⟨?_, ?_, error_bound hβ₀.le hC hA' haxes (hm B hB 1 le_rfl)⟩
  · rw [log_prod_eq haxes]
    have hhi (b : ℕ) (hb : b ∈ B) (_ : x ≤ b) : log (b : ℝ) ≤ 1 * log (2 * x) := by
      rw [one_mul]
      have hb' : 0 < (b : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (haxes b hb))
      exact Real.log_le_log hb' (by exact_mod_cast (le_peak hb).trans hx₁)
    have hl := hu (f := fun b : ℕ => log (b : ℝ))
      (fun b hb => Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))) zero_le_one hhi
    have hD' : log 4 + J ≤ D := by unfold D; linarith only [he]
    refine hl.trans ?_
    linarith only [prime_log_head x, mul_le_mul_of_nonneg_right hD' hx'.le,
      mul_le_mul_of_nonneg_left hxq hD₀]
  · change ratio B ≤ D * log (2 * q)
    have hhi := hu ratio_nonneg (K := 4 / (x : ℝ)) (by positivity)
      (fun b hb hxb => ratio_upper hx (haxes b hb) hxb)
    have hcancel : 4 / (x : ℝ) * J * x = 4 * J := by field_simp
    rw [hcancel] at hhi
    obtain ⟨hr, hlog⟩ := ratio_log haxes
    have hmertens : (∑ p ∈ x.primesLE, ratioTerm p) ≤ 1 + log (20 * log (2 * x)) :=
      mertens x hx
    have hlx : 0 < log (2 * x) := by linarith only [half_le_log_twice hx]
    have hD' : Real.exp (1 + 4 * J) * 20 ≤ D := by unfold D; linarith only [h4, hJ]
    calc
      ratio B = Real.exp (log (ratio B)) := (Real.exp_log hr).symm
      _ ≤ Real.exp (1 + 4 * J + log (20 * log (2 * x))) := by
        apply Real.exp_monotone
        linarith only [hlog, hhi, hmertens]
      _ = Real.exp (1 + 4 * J) * 20 * log (2 * x) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ D * log (2 * q) :=
        mul_le_mul hD' (Real.log_le_log (by positivity) (by linarith)) hlx.le hD₀

end

end Unity.MergedAxes
