import UniformCount.DenseLiftSlice
import UniformCount.DenseLiftMertens

/-! The loss from arbitrary multiplicities is zero. Every prime at most the
cutoff is charged at most once. The remaining part is squarefree and rough. -/

noncomputable section
open Finset Unity.CyclotomicSlice
open scoped Classical

namespace UniformCount.Dense

private theorem extend_prime_set {m : ℕ} (hm : 0 < m) (S : Finset (R m))
    (hS : IndependentSums S (fun x => x.val)) (A : Finset ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) :
    ∃ T : Finset (R (m * ∏ p ∈ A, p)), T.card = S.card * (∏ p ∈ A, (p - 1)) ∧
      IndependentSums T (fun x => x.val) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, mul_one, mul_one]
    exact ⟨S, rfl, hS⟩
  | @insert p A hp ih =>
    have hpr := hA p (mem_insert_self _ _)
    have hsub : ∀ q ∈ A, Nat.Prime q := fun q hq => hA q (mem_insert_of_mem hq)
    have hpos : 0 < m * ∏ q ∈ A, q :=
      Nat.mul_pos hm (prod_pos fun q hq => (hsub q hq).pos)
    obtain ⟨T, hc, ht⟩ := ih hsub
    obtain ⟨U, hu, hend⟩ := lift_omit_one T hpos hpr ht
    rw [prod_insert hp, prod_insert hp,
      show m * (p * ∏ q ∈ A, q) = (m * ∏ q ∈ A, q) * p from by ring]
    exact ⟨U, by rw [hu, hc]; ring, hend⟩

private theorem extend_repeated_list {m Q : ℕ} (hm : 0 < m) (h : DenseAt m Q)
    (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p ∧ p ∣ m) :
    0 < m * L.prod ∧ DenseAt (m * L.prod) Q := by
  induction L with
  | nil => simpa only [List.prod_nil, mul_one] using And.intro hm h
  | cons p L ih =>
    obtain ⟨hp, hd⟩ := hL p (List.mem_cons_self ..)
    obtain ⟨hpos, hT⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, show m * (p * L.prod) = m * L.prod * p from by ring]
    exact ⟨Nat.mul_pos hpos hp.pos, lift_repeated hpos hp (dvd_mul_of_dvd_left hd _) hT⟩

/-- Extend from one copy of each prime factor to the original order. -/
theorem lift_from_primeFactors {n Q : ℕ} (hn : 0 < n)
    (h : DenseAt (∏ p ∈ n.primeFactors, p) Q) : DenseAt n Q := by
  let m := ∏ p ∈ n.primeFactors, p
  have hm : 0 < m := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  obtain ⟨d, hd⟩ : m ∣ n := Nat.prod_primeFactors_dvd n
  have hdpos : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hd
    exact hn.ne' hd
  have hL (p : ℕ) (hp : p ∈ d.primeFactorsList) : Nat.Prime p ∧ p ∣ m := by
    obtain ⟨hp', hd'⟩ := (Nat.mem_primeFactorsList hdpos).mp hp
    have hdvd : p ∣ n := by rw [hd]; exact dvd_mul_of_dvd_right hd' _
    have hmem := Nat.mem_primeFactors.mpr ⟨hp', hdvd, hn.ne'⟩
    exact ⟨hp', dvd_prod_of_mem (fun q => q) hmem⟩
  have hfull := (extend_repeated_list hm h d.primeFactorsList hL).2
  rw [Nat.prod_primeFactorsList hdpos, ← hd] at hfull
  exact hfull

/-- A density of 2^(-12) on products of distinct primes above 2^64 implies
a density of 2^(-26) for all positive orders. -/
theorem lift_all (h : ∀ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p ∧ cutoff < p) → DenseAt (∏ p ∈ S, p) (2^12))
    (n : ℕ) (hn : 0 < n) : DenseAt n (2^26) := by
  apply lift_from_primeFactors hn
  let H := n.primeFactors.filter (fun p => cutoff < p)
  let A := n.primeFactors.filter (fun p => ¬cutoff < p)
  have hH (p : ℕ) (hp : p ∈ H) : Nat.Prime p ∧ cutoff < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hA (p : ℕ) (hp : p ∈ A) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hsmall : A ⊆ cutoff.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨le_of_not_gt (mem_filter.mp hp).2, hA p hp⟩
  have he : (∏ p ∈ H, p) * (∏ p ∈ A, p) = ∏ p ∈ n.primeFactors, p :=
    prod_filter_mul_prod_filter_not n.primeFactors (fun p => cutoff < p) (fun p => p)
  have hpos : 0 < ∏ p ∈ H, p := prod_pos fun p hp => (hH p hp).1.pos
  obtain ⟨S, hc, hs⟩ := h H hH
  obtain ⟨T, hT, ht⟩ := extend_prime_set hpos S hs A hA
  rw [← he]
  refine ⟨T, ?_, ht⟩
  rw [hT]
  calc
    _ ≤ (S.card * 2^12) * ((∏ p ∈ A, (p - 1)) * 2^14) :=
      Nat.mul_le_mul hc (small_prime_product_bound A hsmall)
    _ = _ := by ring

end UniformCount.Dense
