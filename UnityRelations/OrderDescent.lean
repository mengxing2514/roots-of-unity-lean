module

public import UnityRelations.CyclotomicSlice
public import UnityRelations.SplitWords

@[expose] public section

namespace Unity.Words

open Unity.CyclotomicSlice
open scoped Classical

private theorem row_sums_eq {n p : ℕ} (hn : 0 < n) (S : Slice n p)
    {s t : Multiset ℂ} (hs : OnRoots (n * p) s) (ht : OnRoots (n * p) t)
    (h : s.sum = t.sum) (cut : p ∣ n ∨ s.card + t.card < p) :
    ∀ i, (rows S s i).sum = (rows S t i).sum := by
  let y (i : Fin p) := (rows S s i).sum - (rows S t i).sum
  have hy (i : Fin p) : y i ∈ B n := (B n).sub_mem
    ((B n).multiset_sum_mem _ fun z hz => mem_B hn ⟨z, rows_on S hs i z hz⟩)
    ((B n).multiset_sum_mem _ fun z hz => mem_B hn ⟨z, rows_on S ht i z hz⟩)
  have hzero : ∑ i, S.u i * y i = 0 := by
    simp only [y, mul_sub, Finset.sum_sub_distrib, ← rows_sum S hs, ← rows_sum S ht,
      h, sub_self]
  suffices hz : ∀ i, y i = 0 from fun i => sub_eq_zero.mp (hz i)
  by_cases hpn : p ∣ n
  · exact (S.sum_dvd hpn y hy).mp hzero
  have hc := (S.sum_coprime hpn y hy).mp hzero
  -- If every difference were nonzero, the two multisets together would occupy all p rows.
  have hex : ∃ i, y i = 0 := by
    by_contra hne
    apply (Nat.not_le_of_lt (cut.resolve_left hpn))
    rw [rows_card S hs, rows_card S ht, ← Finset.sum_add_distrib]
    calc
      p = ∑ _i : Fin p, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply Nat.pos_of_ne_zero
        intro hcard
        obtain ⟨hs0, ht0⟩ := Nat.add_eq_zero_iff.mp hcard
        exact hne ⟨i, by simp [y, Multiset.card_eq_zero.mp hs0, Multiset.card_eq_zero.mp ht0]⟩
  obtain ⟨j, hj⟩ := hex
  exact fun i => (hc i j).trans hj

/-- A repeated prime, or a prime larger than the length including the target,
can be removed from the order of a representation of one. -/
theorem lower_order {n p : ℕ} (hn : 0 < n) (hp : p.Prime) {s : Multiset ℂ}
    (hs : OnRoots (n * p) s) (hf : Free s) (h1 : s.sum = 1)
    (cut : p ∣ n ∨ s.card + 1 < p) : OnRoots n s := by
  let S := slice hn hp
  have ht : OnRoots (n * p) ({1} : Multiset ℂ) := by simp [OnRoots]
  have hrows := row_sums_eq hn S hs ht (by simpa using h1) (by simpa using cut)
  intro z hz
  rw [← joinRows_rows S hs] at hz
  unfold joinRows at hz
  obtain ⟨i, hi, him⟩ := Multiset.mem_sum.mp hz
  obtain ⟨x, hx, hxz⟩ := Multiset.mem_map.mp him
  have hne : rows S s i ≠ 0 := by
    intro he
    simp [he] at hx
  -- A nonempty free row must have a nonzero sum, so the target lies in this row too.
  have htne : rows S {1} i ≠ 0 := by
    intro he
    apply (rows_free S hs hf i) _ le_rfl hne
    rw [hrows i, he, Multiset.sum_zero]
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero htne
  have huy : S.u i * y = 1 := by
    apply Multiset.mem_singleton.mp
    rw [← joinRows_rows S ht]
    unfold joinRows
    exact Multiset.mem_sum.mpr ⟨i, hi, Multiset.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hu : S.u i ^ n = 1 := by
    simpa only [mul_pow, rows_on S ht i y hy, mul_one, one_pow] using
      congrArg (fun a : ℂ => a ^ n) huy
  rw [← hxz, mul_pow, hu, rows_on S hs i x hx, one_mul]

end Unity.Words
