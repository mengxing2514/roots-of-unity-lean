module

public import UnityRelations.RationalBasesAssembly
public import UnityRelations.RationalBasesPrefixes
import Mathlib.Tactic.Positivity

/-!
## The single group lower bound in Section 23

We count ordered roots throughout. The interleavings of the prime rows are
already included in the product of the counts for successive prefixes.
-/

@[expose] public section
noncomputable section

namespace Unity.Variable
open Finset
open scoped Classical

namespace BasisCount

variable {n q i : ℕ}

private theorem padding {C : Seed n} {T : Rows n q} (hm : 0 < n * q)
    (V : Finset (Fin i → ℂ)) (hV : ∀ z ∈ V, Full C T z) (r : ℕ)
    (hroom : 2 * (i + r) ≤ n * q) :
    ∃ B : Finset (Fin (i + r) → ℂ),
      (V.card : ℝ) * ((n : ℝ) * q / 2) ^ r ≤ B.card ∧ ∀ z ∈ B, Full C T z := by
  induction r with
  | zero => exact ⟨V, by simp, hV⟩
  | succ r ih =>
    obtain ⟨A, hc, ha⟩ := ih (by omega)
    have h (v) (hv : v ∈ A) : ∃ S : Finset ℂ,
        (n : ℝ) * q / 2 ≤ S.card ∧ ∀ x ∈ S, Full C T (Fin.cons x v : Fin (i + r + 1) → ℂ) := by
      let U := univ.image v
      let S := roots (n * q) \ U
      have hu : U.card ≤ i + r := by
        exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
      have hS : n * q ≤ S.card * 2 := by
        have h' : (roots (n * q)).card ≤ S.card + U.card := card_le_card_sdiff_add_card
        rw [card_roots hm] at h'
        omega
      refine ⟨S, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        exact_mod_cast hS
      · intro x hx
        obtain ⟨hr, hu⟩ := mem_sdiff.mp hx
        apply (ha v hv).prepend ((mem_roots hm).mp hr)
        rintro ⟨j, rfl⟩
        exact hu (mem_image_of_mem v (mem_univ j))
    obtain ⟨B, hb, hB⟩ := branch A (Full C T) ((n : ℝ) * q / 2) h
    refine ⟨B, ?_, hB⟩
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hb

end BasisCount

open BasisCount

/-- The bound in equation (basiscount). The elements of the finite family
are distinct normalized ordered tuples of distinct roots, all of exact common
order `n * q`. Each tuple has its own rational coefficient witness. -/
theorem basiscount {P : Set ℕ} {n q k : ℕ} (hn : 1 < n) (hsq : Squarefree n)
    (hq : q.Prime) (hcop : n.Coprime q)
    (hsize : (q - 1) * n.totient + n.totient + 1 ≤ k) (hroom : 2 * k ≤ n * q)
    (hP : ∀ p : ℕ, p.Prime → p ∣ n * q → p ∈ P) :
    ∃ A : Finset (Fin k → ℂ), (A : Set (Fin k → ℂ)) ⊆ Single P k (n * q) ∧
      (((q - 1) * n.totient).factorial : ℝ) * ((n : ℝ) / n.totient) ^ ((q - 1) * n.totient) *
        ((n : ℝ) * q / 2) ^ (k - (q - 1) * n.totient - n.totient - 1) ≤ (A.card : ℝ) := by
  obtain ⟨C⟩ := seed_exists hsq
  obtain ⟨T⟩ := rows_exist (Nat.zero_lt_of_lt hn) hq hcop
  obtain ⟨W, hc, hw⟩ := prefixes C T (Nat.zero_lt_of_lt hn) hq ((q - 1) * n.totient)
  rw [Nat.descFactorial_self] at hc
  let V := W.image (assemble C)
  have hv : V.card = W.card := card_image_of_injective _ (assemble_injective C)
  have hV (v) (hv : v ∈ V) : Full C T v := by
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hv
    exact assembled C T hn hq hcop (hw w hw').1 (hw w hw').2
  have hk : 1 < k := by
    have hd := Nat.totient_pos.mpr (Nat.zero_lt_of_lt hn)
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsize
  obtain ⟨A, hA, hfull⟩ := BasisCount.padding (Nat.mul_pos (Nat.zero_lt_of_lt hn) hq.pos)
    V hV r hroom
  refine ⟨A, fun z hz => (hfull z hz).single hk (Nat.zero_lt_of_lt hn) hq hcop hP, ?_⟩
  rw [hv] at hA
  rw [show (q - 1) * n.totient + n.totient + 1 + r -
    (q - 1) * n.totient - n.totient - 1 = r by omega]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hA

end Unity.Variable
