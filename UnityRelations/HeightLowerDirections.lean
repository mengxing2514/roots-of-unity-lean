module

public import UnityRelations.GrowthSubstitution
public import UnityRelations.MarkedFrame
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A quantitative version of the independent directions construction.
For an even conductor n we control the excess by 2n and the threshold
by 4n² + 2, uniformly as the conductor varies. -/
noncomputable section
namespace Unity.HeightLower

open Unity.CyclotomicSlice Unity.RootColour Unity.Growth Unity.Marked
open Finset
open scoped Classical

variable {n p : ℕ} {K L : Subfield ℂ} {ι : Type} [Fintype ι] {a : ι → ℂ}

theorem separate (ha : LinearIndependent K a) (c : ι → ℂ) (hc : ∀ i, c i ∈ K)
    (he : (∑ i, a i * c i) = 0) (i : ι) : c i = 0 := by
  let w : ι → K := fun j => ⟨c j, hc j⟩
  have hz : ∑ j, w j • a j = 0 := by
    simpa only [w, Subfield.smul_def, smul_eq_mul, mul_comm] using he
  exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp ha w hz i)

/-- The nontrivial rows of a normalised slice, with signs reversed. -/
theorem prime_row (hn : 0 < n) (he : Even n) (hp : p.Prime) (hnd : ¬ p ∣ n) :
    ∃ u : Fin (p - 1) → ℂ, (∀ j, u j ^ (n * p) = 1) ∧
      (∑ j, u j) = 1 ∧ LinearIndependent (B n) u := by
  cases p with
  | zero => exact (Nat.not_prime_zero hp).elim
  | succ d =>
    let D := frame hn he hp hnd
    let u (j : Fin d) := -D.S.u j.succ
    refine ⟨u, ?_, ?_, ?_⟩
    · intro j
      have h := (D.S.e (j.succ, ⟨1, one_pow n⟩)).property
      rw [D.S.coe_e, mul_one] at h
      exact ((he.mul_right (d+1)).neg_pow _).trans h
    · have hsum : ∑ i, D.S.u i = 0 := by
        simpa using (D.S.sum_coprime hnd (fun _ => 1) (fun _ => (B n).one_mem)).mpr
          (fun _ _ => rfl)
      rw [Fin.sum_univ_succ, D.base] at hsum
      change ∑ j : Fin d, -D.S.u j.succ = 1
      rw [sum_neg_distrib]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
    · apply Fintype.linearIndependent_iff.mpr
      intro c hc j
      change (∑ i : Fin d, c i • u i) = 0 at hc
      let y : Fin (d+1) → ℂ := Fin.cases 0 fun k => (c k : ℂ)
      have hy (i) : y i ∈ B n := by
        exact Fin.cases (B n).zero_mem (fun k => (c k).property) i
      have hz : (∑ i, D.S.u i * y i) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Subfield.smul_def, smul_eq_mul, u, mul_neg, sum_neg_distrib, neg_eq_zero] at hc
        simpa only [y, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, mul_comm] using! hc
      apply Subtype.ext
      exact (D.S.sum_coprime hnd y hy).mp hz j.succ 0

private theorem extend_independent (hKL : K ≤ L) (ha : LinearIndependent L a)
    (ha0 : ∀ i, IsRoot (a i)) (ha1 : ∑ i, a i = 1)
    (r : ι → ℕ) (b : ∀ i, Fin (r i) → ℂ)
    (hb : ∀ i, LinearIndependent K (b i)) (hb0 : ∀ i j, IsRoot (b i j) ∧ b i j ∈ L)
    (hb1 : ∀ i, ∑ j, b i j = 1) :
    ∃ u : Fin (∑ i, r i) → ℂ, (∀ j, IsRoot (u j)) ∧
      (∑ j, u j) = 1 ∧ LinearIndependent K u := by
  let J := Σ i, Fin (r i)
  let u (j : J) := a j.1 * b j.1 j.2
  have hu : LinearIndependent K u := by
    apply Fintype.linearIndependent_iff.mpr
    rintro c hc ⟨i,j⟩
    let x (i) := ∑ k, b i k * (c ⟨i,k⟩ : ℂ)
    have hx (i) : x i ∈ L := L.sum_mem fun k _ => L.mul_mem (hb0 i k).2 (hKL (c _).property)
    have hsum : ∑ i, a i * x i = 0 := by
      rw [Fintype.sum_sigma] at hc
      simpa only [x, mul_sum, Subfield.smul_def, smul_eq_mul, u, mul_comm,
        mul_left_comm, mul_assoc] using hc
    apply Subtype.ext
    exact separate (hb i) (fun k => (c ⟨i,k⟩ : ℂ)) (fun _ => (c _).property)
      (separate ha x hx hsum i) j
  have hus : (∑ j : J, u j) = 1 := by
    rw [Fintype.sum_sigma]
    simp only [u, ← mul_sum, hb1, mul_one, ha1]
  let e : Fin (∑ i, r i) ≃ J := Fintype.equivOfCardEq (by simp [J, Fintype.card_sigma])
  exact ⟨u ∘ e, fun j => root_mul (ha0 _) (hb0 _ _).1, (e.sum_comp u).trans hus,
    hu.comp e e.injective⟩

private theorem count_steps {s m k : ℕ} (hk : 0 < k) (hs : s ≤ m) (hm : m ≤ 2*s) :
    ∃ t ≤ s, m ≤ s + t*k ∧ s + t*k ≤ m + k := by
  have hsk : s ≤ s * k := by simpa using Nat.mul_le_mul_left s hk
  have hex : ∃ t, m ≤ s + t*k := ⟨s, by omega⟩
  let t := Nat.find hex
  refine ⟨t, Nat.find_min' hex (by omega : m ≤ s + s*k), Nat.find_spec hex, ?_⟩
  by_cases ht : t = 0
  · simp [ht]; omega
  have hprev : s + (t-1)*k < m :=
    Nat.lt_of_not_ge (Nat.find_min hex (show t-1 < t by omega))
  have hmul : (t-1)*k + k = t*k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

theorem directions (hn : 2 ≤ n) (he : Even n) (m : ℕ) (hm : 4*n*n + 2 ≤ m) :
    ∃ b : ℕ, m ≤ b ∧ b ≤ m + 2*n ∧ ∃ v : Fin b → ℂ,
      (∀ i, IsRoot (v i)) ∧ (∑ i, v i) = 1 ∧ LinearIndependent (B n) v := by
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hn' : 0 < n := by omega
  have hnp := Nat.mul_pos hn' hp.pos
  have hp' := Nat.not_dvd_of_pos_of_lt hn' hp1
  have hbound : 2 * (n*p + 1) ≤ m := by nlinarith [Nat.mul_le_mul_left n hp2]
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul ((m+1)/2) (by omega)
  have hq' : ¬ q ∣ n*p := Nat.not_dvd_of_pos_of_lt hnp (by omega)
  obtain ⟨a, ha0, ha1, ha⟩ := prime_row hnp (he.mul_right p) hq hq'
  obtain ⟨t, ht, hl, hu⟩ := count_steps (s := q-1) (m := m) (k := p-2)
    (by omega) (by omega) (by omega)
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin (q-1))).card by simpa using ht)
  let r (i : Fin (q-1)) := 1 + if i ∈ T then p - 2 else 0
  have hr : ∑ i, r i = q-1 + t*(p-2) := by
    simp only [r, sum_add_distrib, sum_ite_mem]
    simp [hT]
  have hrow (i : Fin (q-1)) : ∃ u : Fin (r i) → ℂ, LinearIndependent (B n) u ∧
      (∀ j, IsRoot (u j) ∧ u j ∈ B (n*p)) ∧ (∑ j, u j) = 1 := by
    by_cases h : i ∈ T
    · rw [show r i = p-1 by simp [r, h]; omega]
      obtain ⟨u, hu0, hu1, hu⟩ := prime_row hn' he hp hp'
      exact ⟨u, hu, fun j => ⟨⟨_, hnp, hu0 j⟩, mem_B hnp ⟨_, hu0 j⟩⟩, hu1⟩
    · rw [show r i = 1 by simp [r, h]]
      refine ⟨fun _ => 1, ?_, fun _ => ⟨⟨1, Nat.one_pos, one_pow _⟩, (B _).one_mem⟩, by simp⟩
      apply Fintype.linearIndependent_iff.mpr
      intro c hc j
      rw [show j = 0 from Subsingleton.elim _ _]
      apply Subtype.ext
      change (c 0 : ℂ) = 0
      simpa only [Fin.sum_univ_one, Subfield.smul_def, smul_eq_mul, mul_one] using hc
  choose u hu hu0 hu1 using hrow
  have hK : B n ≤ B (n*p) := by
    have hsub : {z : ℂ | z ^ n = 1} ⊆ {z : ℂ | z ^ (n*p) = 1} := by
      intro z hz
      change z ^ n = 1 at hz
      change z ^ (n*p) = 1
      rw [pow_mul, hz, one_pow]
    exact fun _ hx => IntermediateField.adjoin.mono ℚ _ _ hsub hx
  exact ⟨∑ i, r i, by omega, by omega, extend_independent hK ha
    (fun i => ⟨_, Nat.mul_pos hnp hq.pos, ha0 i⟩) ha1 r u hu hu0 hu1⟩

end Unity.HeightLower
end
