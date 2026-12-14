module

public import UnityRelations.MiddleBase
public import UnityRelations.HeightModuli
public import UnityRelations.RowSampling
import Mathlib.Tactic.Ring

/-! # Charging successive middle primes -/

@[expose] public section
noncomputable section
namespace Unity.HeightLayers
open Unity.MiddleGoal Unity.HeightModuli Unity.RoughSplit Finset Real
open scoped Classical

variable {P N p M r H : ℕ} {A B K D D' : ℝ}

/-- Increasing the coefficient of the number of available slots only
loosens the node estimate. -/
theorem mono {a b c : ℕ} (h : Node A K D r H a b c) (hle : D ≤ D') :
    Node A K D' r H a b c := by
  intro α τ _ U g hi hg E he L hp hz hn v β heq
  obtain ⟨V, hV, hr, hb⟩ := h U g hi hg E he L hp hz hn v β heq
  refine ⟨V, hV, hr, ?_⟩
  intro x hx
  obtain ⟨hs, hc⟩ := hb x hx
  exact ⟨hs, hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)))⟩

/-- The inserted prime is coprime to all remaining coordinates. -/
theorem coprime (hdiv : p * M ∣ m P N) :
    p.Coprime (n P N * (M * d P N)) ∧ (p*M).Coprime (d P N) := by
  have h₁ := (nmd_squarefree P N).squarefree_of_dvd
    (mul_dvd_mul (mul_dvd_mul (dvd_refl _) hdiv) (dvd_refl _))
  have h₂ := (md_squarefree P N).squarefree_of_dvd (mul_dvd_mul hdiv (dvd_refl _))
  rw [show n P N * (p*M) * d P N = p * (n P N * (M * d P N)) by ring] at h₁
  exact ⟨Nat.coprime_of_squarefree_mul h₁, Nat.coprime_of_squarefree_mul h₂⟩

/-- A common value of K works for every partial product of middle primes. -/
theorem price (hP : 2 ≤ P) (hdiv : M ∣ m P N) (hm : 0 < M)
    (hK : log (400*exp 1) + log (log (2*(P : ℝ))) +
      (log 2 + 2 * log B) + 12*A + 8 ≤ K) :
    log (((M*d P N : ℕ) : ℝ) / (M*d P N).totient) +
      (log 2 + 2 * log B) + 12*A + 8 ≤ K := by
  have hh : 0 < ((M*d P N : ℕ) : ℝ) / (M*d P N).totient :=
    zero_lt_one.trans_le (RowSampling.one_le_ratio _ (Nat.mul_pos hm (d_pos P N)))
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have ht : 0 < log (2*(P : ℝ)) := log_pos (by linarith)
  have hv := log_le_log hh (ratio hP hdiv)
  rw [log_mul (by positivity) ht.ne'] at hv
  linarith only [hv, hK]

/-- Add one prime at a time. At intermediate stages the cost uses the
actual sum of reciprocals of the primes already inserted. -/
theorem along (hP : 2 ≤ P)
    (hl : Leaf A K r H (n P N) (d P N))
    (hs : ∀ {p M : ℕ} {D : ℝ}, p.Prime → 0 < M → p*M ∣ m P N →
      Node A K D r H (n P N) M (d P N) →
      Node A K (D + 12/(p : ℝ)) r H (n P N) (p*M) (d P N)) :
    Node A K (1+12*log (800*exp 1)) r H (n P N) (m P N) (d P N) := by
  have build (S : Finset ℕ) (hS : S ⊆ mid P N) :
      Node A K (1 + 12 * ∑ q ∈ S, (q : ℝ)⁻¹) r H (n P N) (modulus S) (d P N) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty, mul_zero, add_zero, show modulus ∅ = 1 from prod_empty]
      intro α τ _ U
      exact MiddleBase.base hl U
    | @insert q S hq ih =>
      have hsub : S ⊆ mid P N := (subset_insert q S).trans hS
      have hp := mid_primes P N q (hS (mem_insert_self q S))
      have hm : 0 < modulus S := modulus_pos fun z hz => mid_primes P N z (hsub hz)
      have hd : modulus (insert q S) ∣ m P N :=
        prod_dvd_prod_of_subset _ _ (fun z => z) hS
      have he : modulus (insert q S) = q * modulus S := prod_insert hq
      rw [he] at hd ⊢
      rw [sum_insert hq, show 1 + 12 * ((q : ℝ)⁻¹ + ∑ z ∈ S, (z : ℝ)⁻¹) =
        (1 + 12 * ∑ z ∈ S, (z : ℝ)⁻¹) + 12/(q : ℝ) by ring]
      intro α τ _ U
      exact hs hp hm hd (ih hsub) U
  intro α τ _ U
  exact mono (build _ (Subset.refl _)) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_mid hP N) (by norm_num))) U

end Unity.HeightLayers
end
