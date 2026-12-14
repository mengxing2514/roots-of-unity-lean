module

public import UnityRelations.PrimeProducts

@[expose] public section

namespace Unity.PrimeProducts

open Finset Real
open scoped Classical

noncomputable section

variable {P : Set ℕ} {s : Finset ℕ}

private theorem log_factor_sandwich {p : ℕ} (hp : Nat.Prime p) :
    (p : ℝ)⁻¹ ≤ log ((p : ℝ) / (p - 1)) ∧
      log ((p : ℝ) / (p - 1)) ≤ 2 * (p : ℝ)⁻¹ := by
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : (0 : ℝ) < p - 1 := by linarith
  have hpos := div_pos h₀ h₁
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv, inv_div] at h
    have he : ((p : ℝ) - 1) / p - 1 = -(p : ℝ)⁻¹ := by field_simp; ring
    linarith only [h, he]
  · refine (Real.log_le_sub_one_of_pos hpos).trans ?_
    field_simp
    linarith

theorem rho_bounded (hP : Summable (fun p : {p : ℕ // p.Prime ∧ p ∈ P} => (p.val : ℝ)⁻¹)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, rho P x ≤ C := by
  let f := fun p : {p : ℕ // p.Prime ∧ p ∈ P} => (p.val : ℝ)⁻¹
  refine ⟨exp (2 * ∑' p, f p), Real.exp_pos _, ?_⟩
  intro x
  have hmem (p) (hp : p ∈ primeSet P x) : Nat.Prime p ∧ p ∈ P :=
    ⟨(mem_primeSet.mp hp).1, (mem_primeSet.mp hp).2.1⟩
  let e : ↥(primeSet P x) → {p : ℕ // p.Prime ∧ p ∈ P} :=
    fun p => ⟨p.val, hmem _ p.property⟩
  have hi : Function.Injective e := fun _ _ h => Subtype.ext
    (congrArg (fun p : {p : ℕ // p.Prime ∧ p ∈ P} => p.val) h)
  have hsum : ∑ p ∈ primeSet P x, (p : ℝ)⁻¹ ≤ ∑' p, f p := by
    have hle := hP.sum_le_tsum ((primeSet P x).attach.image e) (fun _ _ => by positivity)
    rw [Finset.sum_image hi.injOn] at hle
    rw [← Finset.sum_attach (primeSet P x) (fun p : ℕ => (p : ℝ)⁻¹)]
    exact hle
  apply (Real.log_le_iff_le_exp (rho_pos P x)).mp
  change log (euler (primeSet P x)) ≤ _
  rw [log_euler (primeSet_primes P x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => (log_factor_sandwich (hmem p hp).1).2

theorem euler_unbounded
    (hP : ¬Summable (fun p : {p : ℕ // p.Prime ∧ p ∈ P} => (p.val : ℝ)⁻¹))
    (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ∈ P) ∧ C < euler S := by
  by_contra! h
  apply hP
  apply summable_of_sum_le (c := log C) (fun p => by change 0 ≤ (p.val : ℝ)⁻¹; positivity)
  intro T
  let S := T.image Subtype.val
  have hs (p) (hp : p ∈ S) : Nat.Prime p ∧ p ∈ P := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  have hp : ∀ p ∈ S, Nat.Prime p := fun p hq => (hs p hq).1
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_euler hp)) (h S hs)
  rw [log_euler hp] at hlog
  refine le_trans ?_ hlog
  change _ ≤ ∑ p ∈ T.image Subtype.val, _
  rw [Finset.sum_image (Subtype.val_injective.injOn)]
  exact Finset.sum_le_sum fun p _ => (log_factor_sandwich p.property.1).1

end

end Unity.PrimeProducts
