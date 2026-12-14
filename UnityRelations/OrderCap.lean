module

public import UnityRelations.RootScale
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# An explicit common order for a word of sum one

Once the single-prime descent is available, the least common order is
squarefree and every prime factor is at most the length of the word plus one.
-/

namespace Unity.Words

/-- Product of all primes at most k + 1. -/
def cap (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (k + 2)).filter Nat.Prime, p

theorem cap_pos (k : ℕ) : 0 < cap k := by
  unfold cap
  exact Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

/-- The only input from cyclotomic descent is the reduction by one prime.
The conclusion holds for the actual multiset, with all repetitions retained. -/
theorem on_cap
    (lower : ∀ {n p : ℕ}, 0 < n → p.Prime → ∀ {s : Multiset ℂ},
      OnRoots (n * p) s → Free s → s.sum = 1 →
      (p ∣ n ∨ s.card + 1 < p) → OnRoots n s)
    {s : Multiset ℂ} (hr : ∀ z ∈ s, Unity.RootColour.IsRoot z)
    (hf : Free s) (h1 : s.sum = 1) : OnRoots (cap s.card) s := by
  classical
  have hex := common_order hr
  let m := Nat.find hex
  have hm : 0 < m ∧ OnRoots m s := Nat.find_spec hex
  have hfactor : ∀ {p n : ℕ}, p.Prime → m = n * p → ¬ p ∣ n ∧ p ≤ s.card + 1 := by
    intro p n hp heq
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      have hm0 : m = 0 := by rw [heq, hn0, zero_mul]
      exact hm.1.ne' hm0
    have hlt : n < m := by
      rw [heq]
      exact lt_mul_of_one_lt_right hn hp.one_lt
    have hs : OnRoots (n * p) s := heq ▸ hm.2
    have hbad (h : p ∣ n ∨ s.card + 1 < p) : False :=
      (not_le_of_gt hlt) (Nat.find_min' hex ⟨hn, lower hn hp hs hf h1 h⟩)
    exact ⟨fun h => hbad (Or.inl h), le_of_not_gt fun h => hbad (Or.inr h)⟩
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdiv
    obtain ⟨a, ha⟩ := hdiv
    have heq : m = p * a * p := by rw [ha]; ac_rfl
    exact (hfactor hp heq).1 ⟨a, rfl⟩
  have hsub : m.primeFactors ⊆ (Finset.range (s.card + 2)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp', ⟨a, ha⟩, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := (hfactor hp' (ha.trans (Nat.mul_comm p a))).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'⟩
  have hdvd : m ∣ cap s.card := by
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod
    exact hprod
  obtain ⟨a, ha⟩ := hdvd
  intro z hz
  rw [ha, pow_mul, hm.2 z hz, one_pow]

end Unity.Words
