module

public import UnityRelations.VariableDefs
public import UnityRelations.PrimeProductsDefs
public import UnityRelations.WeightedFieldRows
public import UnityRelations.CyclotomicSlice

/-!
## Mann's order bound for rational witnesses

A repeated prime, or a missing row on a new axis, forces every row sum
to vanish. Minimality leaves only the row of the distinguished term.
-/

@[expose] public section
noncomputable section

namespace Unity.Variable

open CyclotomicSlice WeightedField RootColour PrimeProducts
open scoped Classical

variable {I : Type*} {s : Finset I} {z : I → ℂ} {b : I → ℚ} {v : I}

private theorem reduce_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hv : v ∈ s) (hone : z v = 1) (hz : ∀ i ∈ s, z i ^ (n * p) = 1)
    (hs : (∑ i ∈ s, (b i : ℂ) * z i) = 0)
    (hmin : ∀ A ⊆ s, A.Nonempty → A ≠ s → (∑ i ∈ A, (b i : ℂ)*z i) ≠ 0)
    (cut : p ∣ n ∨ s.card < p) : ∀ i ∈ s, z i ^ n = 1 := by
  let S := slice hn hp
  let j (i : I) := (address S (z i)).1
  let y (i : I) := (address S (z i)).2
  let A (r : Fin p) := s.filter (fun i => j i = r)
  let w (r : Fin p) := ∑ i ∈ A r, (b i : ℂ) * (y i : ℂ)
  have hw (r : Fin p) : w r ∈ B n :=
    (B n).sum_mem fun i _ => (B n).mul_mem (SubfieldClass.ratCast_mem _ _) (mem_B hn _)
  have hrow (r : Fin p) : S.u r * w r = ∑ i ∈ A r, (b i : ℂ) * z i := by
    unfold w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    rw [mul_left_comm, ← he]
    exact congrArg (fun u : ℂ => (b i : ℂ)*u) (address_spec S (hz i hi))
  have hzero : ∑ r, S.u r * w r = 0 := by
    simp_rw [hrow]
    exact (Finset.sum_fiberwise s j (fun i => (b i : ℂ) * z i)).trans hs
  have hvan : ∀ r, w r = 0 := by
    by_cases hd : p ∣ n
    · exact (S.sum_dvd hd w hw).mp hzero
    have hsame := (S.sum_coprime hd w hw).mp hzero
    have hex : ∃ r, r ∉ s.image j := by
      by_contra! hbad
      have hsub : (Finset.univ : Finset (Fin p)) ⊆ s.image j := fun i _ => hbad i
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      exact (cut.resolve_left hd).not_ge hcard
    obtain ⟨r, hr⟩ := hex
    have he : A r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mp hi⟩)
    intro l
    rw [hsame l r, show w r = 0 from by simp [w, he]]
  have hall : A (j v) = s := by
    by_contra h
    exact hmin (A (j v)) (Finset.filter_subset (fun i => j i = j v) s)
      ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩ h
      ((hrow (j v)).symm.trans (by rw [hvan, mul_zero]))
  have hu : S.u (j v) ^ n = 1 := by
    have he : S.u (j v) * (y v : ℂ) = 1 := (address_spec S (hz v hv)).trans hone
    simpa only [mul_pow, (y v).property, mul_one, one_pow] using
      congrArg (fun u : ℂ => u ^ n) he
  intro i hi
  have he : j i = j v :=
    (Finset.mem_filter.mp (show i ∈ A (j v) by rw [hall]; exact hi)).2
  have hzi : S.u (j i) * (y i : ℂ) = z i := address_spec S (hz i hi)
  rw [← hzi, mul_pow, he, hu, (y i).property, one_mul]

/-- A squarefree common exponent dividing any given common exponent. -/
theorem mann_divisor {d : ℕ} (hd : 0 < d) (hv : v ∈ s) (hone : z v = 1)
    (hz : ∀ i ∈ s, z i ^ d = 1)
    (hs : (∑ i ∈ s, (b i : ℂ) * z i) = 0)
    (hmin : ∀ A ⊆ s, A.Nonempty → A ≠ s → (∑ i ∈ A, (b i : ℂ) * z i) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ∣ d ∧ Squarefree m ∧ (∀ p ∈ m.primeFactors, p ≤ s.card) ∧
      ∀ i ∈ s, z i ^ m = 1 := by
  have hex : ∃ m : ℕ, 0 < m ∧ m ∣ d ∧ ∀ i ∈ s, z i ^ m = 1 := ⟨d, hd, dvd_refl _, hz⟩
  let m := Nat.find hex
  have hm : 0 < m ∧ m ∣ d ∧ ∀ i ∈ s, z i ^ m = 1 := Nat.find_spec hex
  have hf {p n : ℕ} (hp : p.Prime) (he : m = n*p) : ¬p ∣ n ∧ p ≤ s.card := by
    have hnd : n ∣ m := he.symm ▸ Nat.dvd_mul_right n p
    have hn := Nat.pos_of_dvd_of_pos hnd hm.1
    have hlt : n < m := by rw [he]; exact lt_mul_of_one_lt_right hn hp.one_lt
    have hz' : ∀ i ∈ s, z i ^ (n*p) = 1 := he ▸ hm.2.2
    have bad (h : p ∣ n ∨ s.card < p) : False :=
      hlt.not_ge (Nat.find_min' hex ⟨hn, hnd.trans hm.2.1, reduce_prime hn hp hv hone hz' hs hmin h⟩)
    exact ⟨fun h => bad (Or.inl h), le_of_not_gt fun h => bad (Or.inr h)⟩
  refine ⟨m, hm.1, hm.2.1, Nat.squarefree_iff_prime_squarefree.mpr ?_, ?_, hm.2.2⟩
  · rintro p hp ⟨a, ha⟩
    exact (hf hp (show m = p*a*p by rw [ha]; ac_rfl)).1 ⟨a, rfl⟩
  · intro p h
    obtain ⟨hp, ⟨n, he⟩, _⟩ := Nat.mem_primeFactors.mp h
    exact (hf hp (he.trans (Nat.mul_comm p n))).2

theorem mann (hv : v ∈ s) (hone : z v = 1) (hr : ∀ i ∈ s, IsRoot (z i))
    (_hb : ∀ i ∈ s, b i ≠ 0) (hs : (∑ i ∈ s, (b i : ℂ) * z i) = 0)
    (hmin : ∀ A ⊆ s, A.Nonempty → A ≠ s → (∑ i ∈ A, (b i : ℂ) * z i) ≠ 0) :
    ∀ i ∈ s, z i ^ (∏ p ∈ Nat.primesLE s.card, p) = 1 := by
  choose f hf hpow using fun i : s => hr i.val i.property
  let d := ∏ i : s, f i
  have hd : 0 < d := Finset.prod_pos fun i _ => hf i
  have hz : ∀ i ∈ s, z i ^ d = 1 := by
    intro i hi
    let j : s := ⟨i,hi⟩
    obtain ⟨l, hl⟩ := (show f j ∣ d from Finset.dvd_prod_of_mem f (Finset.mem_univ j))
    rw [hl, pow_mul, show z i ^ f j = 1 from hpow j, one_pow]
  obtain ⟨m, _, _, hm, hbound, hroot⟩ := mann_divisor hd hv hone hz hs hmin
  have hsub : m.primeFactors ⊆ Nat.primesLE s.card := fun p h =>
    Nat.mem_primesLE.mpr ⟨hbound p h, (Nat.mem_primeFactors.mp h).1⟩
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hm] at hdiv
  obtain ⟨l, hl⟩ := hdiv
  intro i hi
  rw [hl, pow_mul, hroot i hi, one_pow]

end Unity.Variable
