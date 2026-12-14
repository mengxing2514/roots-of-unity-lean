module

public import UnityRelations.RoughRankBasic
public import UnityRelations.RoughRankPower

/-!
# Rational rank density for a squarefree common order
-/

@[expose] public section

noncomputable section
namespace Unity.RoughRank
open Finset
open scoped Classical

/-- The correction factor from the density inequality, using only the
prime divisors of the given common order. -/
def correction (u : ℝ) (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, factor u p

theorem correction_nonneg (u : ℝ) (m : ℕ) : 0 ≤ correction u m :=
  prod_nonneg fun p _ => zero_le_one.trans (one_le_factor u p)

theorem correction_mul {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hc : ¬p ∣ n) (u : ℝ) :
    correction u (n*p) = factor u p * correction u n := by
  have hnot : p ∉ n.primeFactors := fun h => hc (Nat.dvd_of_mem_primeFactors h)
  rw [correction,Nat.primeFactors_mul hn.ne' hp.ne_zero,hp.primeFactors,
    Finset.union_comm,Finset.singleton_union,Finset.prod_insert hnot]
  rfl

/-- Equation (density) for a squarefree order. The finite set may be
empty, and any real exponent at least one is allowed. -/
theorem density {m : ℕ} {u : ℝ} {S : Finset ℂ} (hu : 1 ≤ u)
    (hsq : Squarefree m) (hr : ∀ z ∈ S, z ^ m = 1) :
    (S.card : ℝ) ≤ (rank S : ℝ)^u * correction u m := by
  induction m using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hm : m = 1
    · subst m
      rcases at_one hr with rfl | rfl
      · simp only [card_empty,Nat.cast_zero]
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (correction_nonneg _ _)
      · rw [rank_singleton one_ne_zero]
        simp [correction]
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hm
    have hpos : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
    let n := m / p
    have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hp.pos
    have hlt : n < m := Nat.div_lt_self hpos hp.one_lt
    have he : n*p = m := Nat.div_mul_cancel hdiv
    have hsq' : Squarefree (n*p) := he.symm ▸ hsq
    have hc := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsq').symm
    obtain ⟨T,ht,hs,hk⟩ := split (S := S) hn hp hc (by rw [he]; exact hr)
    have hrow (i) := ih n hlt (S := T i) hsq'.of_mul_left (ht i)
    have hl (j : Fin p) :
        ∑ i, (rank (T i) : ℝ) ≤ (rank S : ℝ) + rank (T j) := by exact_mod_cast hk j
    have hupr := power_sum_bound hp.one_lt hu (fun i => (rank (T i) : ℝ))
      (fun i => Nat.cast_nonneg _) (Nat.cast_nonneg (rank S)) hl
    calc
      (S.card : ℝ) = ∑ i, ((T i).card : ℝ) := by rw [← hs,Nat.cast_sum]
      _ ≤ ∑ i, (rank (T i) : ℝ)^u * correction u n := sum_le_sum fun i _ => hrow i
      _ = (∑ i, (rank (T i) : ℝ)^u) * correction u n := (sum_mul ..).symm
      _ ≤ ((rank S : ℝ)^u * factor u p) * correction u n :=
        mul_le_mul_of_nonneg_right hupr (correction_nonneg _ _)
      _ = (rank S : ℝ)^u * correction u m := by rw [mul_assoc,← correction_mul hn hp hc,he]

end Unity.RoughRank
end
