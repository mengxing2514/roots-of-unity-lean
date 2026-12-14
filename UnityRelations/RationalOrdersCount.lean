module

public import UnityRelations.RationalOrdersParams
public import UnityRelations.PrimeProductsSeries

/-!
# Cost of the fixed positions in the construction of Section 23

The largest prime controls the logarithm of a squarefree order.
This absorbs the cost of the seed in both lower bounds.
-/

@[expose] public section

namespace Unity.RationalOrders

open Unity.PrimeProducts Finset Real Filter
open scoped Classical

noncomputable section

/-- Hypotheses for the ordered basis construction. -/
structure Parameters (P : Set ℕ) (n q k : ℕ) : Prop where
  hn : 1 < n
  hsq : Squarefree n
  hq : q.Prime
  hcop : n.Coprime q
  hsize : (q - 1) * n.totient + n.totient + 1 ≤ k
  hroom : 2 * k ≤ n * q
  hP : ∀ p : ℕ, p.Prime → p ∣ n * q → p ∈ P

/-- Number obtained before simplifying the factorial and the seed cost. -/
def basisLower (n q k : ℕ) : ℝ :=
  (((q - 1) * n.totient).factorial : ℝ) * ((n : ℝ) / n.totient) ^ ((q - 1) * n.totient) *
    ((n : ℝ) * q / 2) ^ (k - (q - 1) * n.totient - n.totient - 1)

variable {n q k b d : ℕ} {P : Set ℕ}

private theorem factorial_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ b * y) :
    x ^ b ≤ (b.factorial : ℝ) * y ^ b * exp b := by
  have hf : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  calc
    x ^ b ≤ ((b : ℝ) * y) ^ b := pow_le_pow_left₀ hx h _
    _ = (b : ℝ) ^ b * y ^ b := mul_pow _ _ _
    _ ≤ (exp b * b.factorial) * y ^ b := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp b (by positivity) b))
      (pow_nonneg hy b)
    _ = _ := by ring

private theorem seed_cost {m : ℝ} (hm : 0 < m) (hlog : log m ≤ 3 * q)
    (hq : 2 ≤ q) (hd : 0 < d) (hk : (q - 1) * d ≤ k) :
    m ^ (d + 1) ≤ exp ((k : ℝ) * 12) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : ((q : ℝ) - 1) * d ≤ k := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ q), ← Nat.cast_mul]
    exact_mod_cast hk
  apply (Real.log_le_iff_le_exp (by positivity : 0 < m ^ (d + 1))).mp
  rw [log_pow, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((d : ℝ) + 1) * (3 * q : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ (2 * d) * (3 * q : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hd'])
      (by positivity)
    _ ≤ _ := by nlinarith only [hk', mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) d)]

private theorem absorb_cost {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hs : b + d + 1 ≤ k)
    (hseed : m ^ (d + 1) ≤ exp ((k : ℝ) * 12))
    (hraw : (m / 2) ^ (k - (d + 1)) ≤ B * exp b) :
    (m / exp 14) ^ k ≤ B := by
  have htwo : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hfill : (2 : ℝ) ^ (k - (d + 1)) ≤ exp ((k : ℝ) * 1) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le k (d + 1))).trans
      (pow_le_pow_left₀ (by norm_num) htwo _)
  have hbk : exp b ≤ exp ((k : ℝ) * 1) := by
    rw [mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast (show b ≤ k by omega))
  rw [div_pow, div_le_iff₀ (by positivity : 0 < exp 14 ^ k), ← Real.exp_nat_mul]
  calc
    _ = ((m / 2) ^ (k - (d + 1)) * 2 ^ (k - (d + 1))) * m ^ (d + 1) := by
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← pow_add,
        Nat.sub_add_cancel (by omega : d + 1 ≤ k)]
    _ ≤ (B * exp ((k : ℝ) * 1) * exp ((k : ℝ) * 1)) * exp ((k : ℝ) * 12) :=
      mul_le_mul (mul_le_mul (hraw.trans (mul_le_mul_of_nonneg_left hbk hB))
        hfill (by positivity) (by positivity)) hseed (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc B, mul_assoc B, ← Real.exp_add, ← Real.exp_add]; ring_nf

theorem cost (h : Parameters P n q k) (hlog : log (↑(n * q) : ℝ) ≤ 3 * q) :
    ((↑(n * q) : ℝ) / exp 14) ^ k ≤ basisLower n q k := by
  let d := n.totient
  let b := (q - 1) * d
  have hq := h.hq.two_le
  have hn := Nat.zero_lt_of_lt h.hn
  have hd : 0 < d := Nat.totient_pos.mpr hn
  have hs : b + d + 1 ≤ k := h.hsize
  have he : (↑(n * q) : ℝ) / 2 ≤ (b : ℝ) * ((n : ℝ) / d) := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    dsimp only [b]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
      mul_assoc, mul_div_cancel₀ _ hd'.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) n)]
  have hm : 0 < (↑(n * q) : ℝ) := by exact_mod_cast Nat.mul_pos hn h.hq.pos
  refine absorb_cost (b := b) (d := d) hm (by unfold basisLower; positivity)
    hs (seed_cost hm hlog hq hd (show b ≤ k by omega)) ?_
  have hr := factorial_cost (by positivity) (by positivity) he
  have hh := mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ ((↑(n * q) : ℝ) / 2) ^ (k - b - d - 1))
  rw [← pow_add, show b + (k - b - d - 1) = k - (d + 1) by omega] at hh
  refine hh.trans_eq ?_
  rw [Nat.cast_mul n q]
  change (b.factorial : ℝ) * ((n : ℝ) / d) ^ b * exp b * ((n : ℝ) * q / 2) ^ (k - b - d - 1)
    = (b.factorial : ℝ) * ((n : ℝ) / d) ^ b * ((n : ℝ) * q / 2) ^ (k - b - d - 1) * exp b
  ring

theorem split_order {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ∈ P) (he : 2 < euler S)
    (hk : 3 * (∏ p ∈ S, p).totient ≤ k) (hr : 2 * k ≤ ∏ p ∈ S, p) :
    ∃ n q : ℕ, Parameters P n q k ∧ n * q = ∏ p ∈ S, p ∧
      ((↑(n * q) : ℝ) / exp 14) ^ k ≤ basisLower n q k := by
  have hne : S.Nonempty := by
    by_contra! h
    simp [h, euler] at he
  let q := S.max' hne
  let n := ∏ p ∈ S.erase q, p
  have hs' : ∀ p ∈ S, Nat.Prime p := fun p h => (hs p h).1
  have hn' : ∀ p ∈ S.erase q, Nat.Prime p :=
    fun p h => hs' p (Finset.mem_erase.mp h).2
  have hqS : q ∈ S := S.max'_mem hne
  have hq : q.Prime := hs' q hqS
  have hmul : n * q = ∏ p ∈ S, p := Finset.prod_erase_mul S (fun p => p) hqS
  have hn : 1 < n := by
    have hp : 0 < n := prime_prod_pos hn'
    by_contra! h
    rw [euler_eq_totient hs', ← hmul, show n = 1 by omega, one_mul,
      Nat.totient_prime hq, Nat.cast_sub hq.pos, Nat.cast_one] at he
    exact (factor_bounds hq).2.not_gt he
  have hc : n.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hd, (Nat.zero_lt_of_lt hn).ne'⟩
    rw [show n.primeFactors = S.erase q from Nat.primeFactors_prod hn'] at hmem
    exact Finset.notMem_erase _ _ hmem
  have hP : ∀ p : ℕ, p.Prime → p ∣ n * q → p ∈ P := by
    intro p hp hd
    rw [hmul] at hd
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, (prime_prod_pos hs').ne'⟩
    rw [Nat.primeFactors_prod hs'] at hm
    exact (hs p hm).2
  rw [← hmul, Nat.totient_mul hc, Nat.totient_prime hq, Nat.mul_comm n.totient] at hk
  have hsize : (q - 1) * n.totient + n.totient + 1 ≤ k := by
    have hd := Nat.totient_pos.mpr (Nat.zero_lt_of_lt hn)
    have hb : n.totient ≤ (q - 1) * n.totient := Nat.le_mul_of_pos_left _
      (by have := hq.two_le; omega)
    omega
  have h : Parameters P n q k :=
    ⟨hn, prime_prod_squarefree hn', hq, hc, hsize, hmul.symm ▸ hr, hP⟩
  refine ⟨n, q, h, hmul, cost h ?_⟩
  rw [hmul]
  have hsub : S ⊆ q.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Finset.le_max' S p hp, hs' p hp⟩
  refine (prime_prod_log_le hsub).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q))
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

end

end Unity.RationalOrders
