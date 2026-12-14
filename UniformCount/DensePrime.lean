import UniformCount.DensePrimeHead

/-! Uniform control of the accumulated cost over any finite set of large primes. -/

noncomputable section
namespace UniformCount.Dense
open Finset Real

private theorem cutoff_pos : 0 < cutoff := by unfold cutoff; positivity

private theorem prefix_mass (S : Finset ℕ) (p : ℕ) (hp : cutoff < p)
    (h : ∀ q ∈ S, q.Prime ∧ cutoff < q ∧ q < p) :
    ∑ q ∈ S, log q / q ≤ log p - 24 * log 2 := by
  have hd : Disjoint S cutoff.primesLE := by
    apply disjoint_left.mpr
    intro q hq hle
    exact (h q hq).2.1.not_ge (Nat.mem_primesLE.mp hle).1
  have hs : S ∪ cutoff.primesLE ⊆ p.primesLE := by
    intro q hq
    apply Nat.mem_primesLE.mpr
    rcases mem_union.mp hq with hm | hm
    · exact ⟨(h q hm).2.2.le, (h q hm).1⟩
    · exact ⟨(Nat.mem_primesLE.mp hm).1.trans hp.le, (Nat.mem_primesLE.mp hm).2⟩
  have hu : ∑ q ∈ S ∪ cutoff.primesLE, log q / q ≤ log p + log 4 := by
    refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans
      (prime_mass_upper p (cutoff_pos.trans hp))
    intro q hq _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_le))
      (Nat.cast_nonneg q)
  rw [sum_union hd] at hu
  have hc : log (cutoff : ℝ) = 64 * log 2 := by
    unfold cutoff
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  have hf : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h2
  linarith only [hu, prime_mass_lower cutoff cutoff_pos, hc, hf, h2]

private def damp (S : Finset ℕ) : ℝ := exp (-(∑ q ∈ S, 1 / (2 * (q : ℝ))))

private theorem prefix_gain (S : Finset ℕ) (p : ℕ) (hp : cutoff < p)
    (h : ∀ q ∈ S, q.Prime ∧ cutoff < q ∧ q < p) :
    (∏ q ∈ S, gain q) ≤ Real.sqrt p / 4096 * damp S := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast cutoff_pos.trans hp
  have hlg : log 4096 = 12 * log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have hs : (∑ q ∈ S, (log q - 1) / (2 * (q : ℝ))) =
      (∑ q ∈ S, log q / q) / 2 - (∑ q ∈ S, 1 / (2 * (q : ℝ))) := by
    rw [Finset.sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    ring
  unfold gain damp
  rw [← Real.exp_sum, ← Real.exp_log (show 0 < Real.sqrt p / 4096 by positivity),
    ← Real.exp_add, Real.exp_le_exp, Real.log_div (by positivity) (by norm_num),
    Real.log_sqrt hp'.le, hlg, hs]
  linarith only [prefix_mass S p hp h]

private theorem damp_step (S : Finset ℕ) (p : ℕ) (hp : 0 < p) (hn : p ∉ S) :
    damp S / p ≤ 4 * (damp S - damp (insert p S)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr : (0 : ℝ) < p := by exact_mod_cast hp
  let x := 1 / (2 * (p : ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p)]
    linarith
  have he : exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x)
      (show 0 ≤ 1 - x / 2 by linarith)
    nlinarith only [hmul, mul_nonneg hx (sub_nonneg.mpr hu)]
  have heq : damp (insert p S) = exp (-x) * damp S := by
    unfold damp x
    rw [sum_insert hn, neg_add, Real.exp_add]
  have hd : 0 ≤ damp S := (Real.exp_pos _).le
  rw [heq, div_eq_mul_one_div, show 1 / (p : ℝ) = 2 * x by unfold x; ring]
  nlinarith only [mul_le_mul_of_nonneg_right he hd]

private theorem debt_bound (S : Finset ℕ)
    (h : ∀ p ∈ S, Nat.Prime p ∧ cutoff < p) : debt S ≤ (1 - damp S) / 1024 := by
  induction S using Finset.induction_on_max with
  | empty => simp [debt, damp]
  | insert p S hmax ih =>
    have hn : p ∉ S := fun hmem => (lt_irrefl p) (hmax p hmem)
    have hp := h p (mem_insert_self p S)
    have hr : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
    have hrest : ∀ q ∈ S, Nat.Prime q ∧ cutoff < q :=
      fun q hq => h q (mem_insert_of_mem hq)
    have hfilter : (insert p S).filter (· < p) = S := by
      ext q
      rw [mem_filter, mem_insert]
      exact ⟨fun hq => hq.1.resolve_left hq.2.ne, fun hq => ⟨Or.inr hq, hmax q hq⟩⟩
    have heq : debt (insert p S) =
        (∏ q ∈ S, gain q) / ((p : ℝ) * Real.sqrt p) + debt S := by
      unfold debt
      rw [sum_insert hn, hfilter]
      congr 1
      apply sum_congr rfl
      intro q hq
      simp only [Finset.filter_insert, ite_eq_right (not_lt_of_ge (hmax q hq).le)]
    have hg := prefix_gain S p hp.2 fun q hq =>
      ⟨(hrest q hq).1, (hrest q hq).2, hmax q hq⟩
    have hb : (∏ q ∈ S, gain q) / ((p : ℝ) * Real.sqrt p) ≤ damp S / p / 4096 := by
      refine (div_le_div_of_nonneg_right hg (by positivity : (0 : ℝ) ≤ p * Real.sqrt p)).trans ?_
      have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hr
      apply le_of_eq
      field_simp
    rw [heq]
    linarith only [ih hrest, hb, damp_step S p hp.1.pos hn]

theorem debt_le (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ cutoff < p) :
    debt S ≤ 1 / 1024 := by
  have hd : 0 ≤ damp S := (Real.exp_pos _).le
  linarith only [debt_bound S h, hd]

end UniformCount.Dense
