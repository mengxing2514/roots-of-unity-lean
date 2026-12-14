module

public import UnityRelations.RationalOrdersCount
public import UnityRelations.RationalBases

/-!
# The lower bound in one cyclic group and the divergence obstruction

The finite families here count ordered tuples, with a separate rational
coefficient witness for each tuple.
-/

@[expose] public section

namespace Unity.RationalOrders

open Unity.PrimeProducts Unity.Variable Finset Real Filter
open scoped Classical

noncomputable section

variable {P : Set ℕ} {n q k : ℕ}

private theorem realize (h : Parameters P n q k) :
    ∃ A : Finset (Fin k → ℂ), (A : Set (Fin k → ℂ)) ⊆ Single P k (n * q) ∧
      basisLower n q k ≤ (A.card : ℝ) :=
  basiscount h.hn h.hsq h.hq h.hcop h.hsize h.hroom h.hP

theorem single_lower_explicit :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, Squarefree m ∧
      (k : ℝ) * log (log k) / 96 ≤ m ∧ (m : ℝ) ≤ 40 * exp 1 * k * log (log k) ∧
      ∃ A : Finset (Fin k → ℂ),
        (A : Set (Fin k → ℂ)) ⊆ Single {p : ℕ | (p : ℝ) ≤ 2 * log k} k m ∧
        ((m : ℝ) / exp 14) ^ k ≤ (A.card : ℝ) := by
  filter_upwards [chosen_orders] with k hk
  obtain ⟨S, hs, he, _, hsize, hroom, hl, hu⟩ := hk
  obtain ⟨n, q, h, hmul, hb⟩ :=
    split_order (P := {p : ℕ | (p : ℝ) ≤ 2 * log k}) hs he hsize hroom
  obtain ⟨A, hA, hc⟩ := realize h
  rw [hmul] at hA hb
  exact ⟨_, prime_prod_squarefree (fun p hp => (hs p hp).1), hl, hu, A, hA, hb.trans hc⟩

theorem single_lower :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, Squarefree m ∧
      c * k * log (log k) ≤ m ∧ (m : ℝ) ≤ C * k * log (log k) ∧
      ∃ A : Finset (Fin k → ℂ),
        (A : Set (Fin k → ℂ)) ⊆ Single {p : ℕ | (p : ℝ) ≤ 2 * log k} k m ∧
        (c * k * log (log k)) ^ k ≤ (A.card : ℝ) := by
  refine ⟨1 / (96 * exp 14), 40 * exp 1, by positivity, by positivity, ?_⟩
  have hlim : Tendsto (fun k : ℕ => Real.log (Real.log k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [single_lower_explicit, hlim.eventually (eventually_ge_atTop 0)]
    with k hk hlog
  change 0 ≤ log (log k) at hlog
  obtain ⟨m, hm, hl, hu, A, hA, ha⟩ := hk
  have hbase : 1 / (96 * exp 14) * k * log (log k) ≤ (m : ℝ) / exp 14 := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ hl
    exact le_of_eq (by field_simp)
  have he : (1 : ℝ) ≤ exp 14 := by linarith only [Real.add_one_le_exp 14]
  exact ⟨m, hm, hbase.trans (div_le_self (by positivity) he), hu, A, hA,
    (pow_le_pow_left₀ (by positivity) hbase _).trans ha⟩

theorem divergent_lower
    (hP : ¬Summable (fun p : {p : ℕ // p.Prime ∧ p ∈ P} => (p.val : ℝ)⁻¹))
    {C : ℝ} (hC : 0 < C) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ A : Finset (Fin k → ℂ),
      (A : Set (Fin k → ℂ)) ⊆ Rational P k ∧ (k.factorial : ℝ) * C ^ k < A.card := by
  obtain ⟨S, hs, he⟩ := euler_unbounded hP (6 + 3 * C * exp 14)
  let m := ∏ p ∈ S, p
  let k := 3 * m.totient
  have hm : 0 < m := prime_prod_pos (fun p hp => (hs p hp).1)
  have hd : 0 < m.totient := Nat.totient_pos.mpr hm
  have ht : 0 < (m.totient : ℝ) := by exact_mod_cast hd
  have hk : 2 ≤ k := by dsimp only [k]; omega
  have hpos : 0 < 3 * C * exp 14 := by positivity
  have he' : 2 < euler S := by linarith only [he, hpos]
  have hmul : (6 + 3 * C * exp 14) * m.totient < (m : ℝ) := by
    rw [euler_eq_totient (fun p hp => (hs p hp).1)] at he
    exact (lt_div_iff₀ ht).mp he
  have hk' : (k : ℝ) = 3 * m.totient := by dsimp only [k]; push_cast; rfl
  have hroom : 2 * k ≤ m := by
    have hr : 2 * (k : ℝ) ≤ m := by
      linarith only [hmul, hk', mul_pos hpos ht]
    exact_mod_cast hr
  have hb : (k : ℝ) * C < (m : ℝ) / exp 14 := by
    rw [lt_div_iff₀ (Real.exp_pos _), hk']
    linarith only [hmul, ht]
  obtain ⟨n, q, h, hprod, hl⟩ := split_order hs he' (le_refl k) hroom
  obtain ⟨A, hA, hc⟩ := realize h
  refine ⟨k, hk, A, hA.trans (single_subset P k (n * q)), ?_⟩
  rw [hprod] at hl
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  calc
    _ ≤ (k : ℝ) ^ k * C ^ k := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = ((k : ℝ) * C) ^ k := (mul_pow _ _ _).symm
    _ < ((m : ℝ) / exp 14) ^ k := pow_lt_pow_left₀ hb (by positivity) (by omega)
    _ ≤ _ := hl.trans hc

end

end Unity.RationalOrders
