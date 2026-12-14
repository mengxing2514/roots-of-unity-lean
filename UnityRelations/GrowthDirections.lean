module

public import UnityRelations.CyclotomicSlice
public import UnityRelations.WordDefs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Independent directions for the growth constants

Fix p larger than the conductor n. Bertrand's theorem supplies a second prime q
for which q - 1 lies between half the target length and the target length.
The q - 1 directions are independent over B (n * p). Replacing a chosen
direction by a copy of the p - 1 directions adds p - 2 terms. This gives
a bounded additive error in the requested length.
-/

namespace Unity.GrowthDirections

open Unity.CyclotomicSlice Unity.RootColour

noncomputable section

variable {n p : ℕ}

/-- Coefficients in a subfield, written in the ambient field to simplify
regrouping finite sums across two different coefficient fields. -/
private def Separate {I : Type} [Fintype I] (K : Subfield ℂ) (a : I → ℂ) : Prop :=
  ∀ c : I → ℂ, (∀ i, c i ∈ K) → (∑ i, a i * c i) = 0 → ∀ i, c i = 0

private theorem Separate.independent {I : Type} [Fintype I] {K : Subfield ℂ} {a : I → ℂ}
    (h : Separate K a) : LinearIndependent K a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hz : (∑ j, a j * (c j : ℂ)) = 0 := by
    simpa only [Subfield.smul_def, smul_eq_mul, mul_comm] using hc
  apply Subtype.ext
  exact h (fun j => c j) (fun j => (c j).property) hz i

private theorem root_mul {x y : ℂ} (hx : IsRoot x) (hy : IsRoot y) : IsRoot (x * y) := by
  obtain ⟨r, hr, hx⟩ := hx
  obtain ⟨s, hs, hy⟩ := hy
  refine ⟨r * s, Nat.mul_pos hr hs, ?_⟩
  rw [mul_pow, pow_mul, hx, one_pow, one_mul, Nat.mul_comm, pow_mul, hy, one_pow]

private theorem B_le_mul (n p : ℕ) : B n ≤ B (n * p) := by
  have hs : {z : ℂ | z ^ n = 1} ⊆ {z : ℂ | z ^ (n * p) = 1} := by
    intro z hz
    change z ^ n = 1 at hz
    change z ^ (n * p) = 1
    rw [pow_mul, hz, one_pow]
  exact fun _ hx => IntermediateField.adjoin.mono ℚ _ _ hs hx

/-- Normalize the p rows by the negative reciprocal of the row at zero.
After deleting that row, the remaining directions have sum one. -/
private theorem prime_family (hn : 0 < n) (hp : p.Prime) (hnd : ¬p ∣ n) :
    ∃ a : Fin (p - 1) → ℂ,
      (∀ i, IsRoot (a i) ∧ a i ∈ B (n * p)) ∧
      (∑ i, a i) = 1 ∧ Separate (B n) a := by
  cases p with
  | zero => exact (Nat.not_prime_zero hp).elim
  | succ k =>
    let S := slice hn hp
    have hN : 0 < n * (k + 1) := Nat.mul_pos hn hp.pos
    have hu (i : Fin (k + 1)) : S.u i ^ (n * (k + 1)) = 1 := by
      let x : R n := ⟨1, one_pow _⟩
      have h := (S.e (i, x)).property
      rw [S.coe_e] at h
      simpa only [x, mul_one] using h
    have hmem (i : Fin (k + 1)) : S.u i ∈ B (n * (k + 1)) := mem_B hN ⟨S.u i, hu i⟩
    have hroot (i : Fin (k + 1)) : IsRoot (S.u i) := ⟨_, hN, hu i⟩
    let v := -(S.u 0)⁻¹
    have hv : IsRoot v := by
      apply IsRoot.neg
      exact ⟨_, hN, by rw [inv_pow, hu, inv_one]⟩
    have hvB : v ∈ B (n * (k + 1)) :=
      (B _).neg_mem ((B _).inv_mem (hmem 0))
    let a : Fin k → ℂ := fun i => v * S.u i.succ
    refine ⟨a, fun i => ⟨root_mul hv (hroot i.succ), (B _).mul_mem hvB (hmem i.succ)⟩,
      ?_, ?_⟩
    · have hz : (∑ i, S.u i) = 0 := by
        simpa using (S.sum_coprime hnd (fun _ => 1) (fun _ => (B n).one_mem)).2
          (fun _ _ => rfl)
      rw [Fin.sum_univ_succ] at hz
      have hrest := neg_eq_iff_add_eq_zero.mpr hz
      change (∑ i : Fin k, v * S.u i.succ) = 1
      rw [← Finset.mul_sum, ← hrest]
      exact (neg_mul_neg _ _).trans (inv_mul_cancel₀ (hroot 0).ne_zero)
    · intro c hc h i
      let y : Fin (k + 1) → ℂ := Fin.cases 0 c
      have hy : ∀ j, y j ∈ B n := by
        rw [Fin.forall_fin_succ]
        exact ⟨(B n).zero_mem, fun j => hc j⟩
      have hprod : v * (∑ j : Fin k, S.u j.succ * c j) = 0 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl (fun j _ => (mul_assoc v (S.u j.succ) (c j)).symm)).trans h
      have hzero := (mul_eq_zero.mp hprod).resolve_left hv.ne_zero
      have hfull : (∑ j, S.u j * y j) = 0 := by
        rw [Fin.sum_univ_succ]
        simpa only [y, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add] using hzero
      have hconst := (S.sum_coprime hnd y hy).1 hfull i.succ 0
      simpa only [y, Fin.cases_succ, Fin.cases_zero] using hconst

/-- A sum over the refined index set first groups by old direction and then
uses independence within each group. -/
private theorem refine_family {I : Type} [Fintype I] {K L : Subfield ℂ}
    (hKL : K ≤ L) {a : I → ℂ} (ha : ∀ i, IsRoot (a i))
    (hs : (∑ i, a i) = 1) (hi : Separate L a)
    (d : I → ℕ) (b : ∀ i, Fin (d i) → ℂ)
    (hb : ∀ i j, IsRoot (b i j) ∧ b i j ∈ L)
    (ht : ∀ i, (∑ j, b i j) = 1) (hj : ∀ i, Separate K (b i)) :
    ∃ f : Fin (∑ i, d i) → ℂ, (∀ i, IsRoot (f i)) ∧
      (∑ i, f i) = 1 ∧ LinearIndependent K f := by
  let J := Σ i, Fin (d i)
  let f : J → ℂ := fun x => a x.1 * b x.1 x.2
  have hf : Separate K f := by
    intro c hc h x
    let y : I → ℂ := fun i => ∑ j, b i j * c ⟨i, j⟩
    have hy : ∀ i, y i ∈ L := fun i =>
      L.sum_mem fun j _ => L.mul_mem (hb i j).2 (hKL (hc ⟨i, j⟩))
    have hya : (∑ i, a i * y i) = 0 := by
      rw [Fintype.sum_sigma] at h
      simpa only [y, Finset.mul_sum, f, mul_assoc] using h
    rcases x with ⟨i, j⟩
    exact hj i (fun k => c ⟨i, k⟩) (fun k => hc ⟨i, k⟩) (hi y hy hya i) j
  have hsum : (∑ x, f x) = 1 := by
    rw [Fintype.sum_sigma]
    simp only [f, ← Finset.mul_sum, ht, mul_one, hs]
  let e : Fin (∑ i, d i) ≃ J :=
    Fintype.equivOfCardEq (by simp [J, Fintype.card_sigma])
  exact ⟨f ∘ e, fun i => root_mul (ha (e i).1) (hb (e i).1 (e i).2).1,
    (e.sum_comp f).trans hsum, hf.independent.comp e e.injective⟩

/-- The unsplit directions use the one-term family. -/
private theorem one_family (K L : Subfield ℂ) :
    ∃ b : Fin 1 → ℂ, (∀ i, IsRoot (b i) ∧ b i ∈ L) ∧
      (∑ i, b i) = 1 ∧ Separate K b := by
  refine ⟨fun _ => 1, fun _ => ⟨⟨1, Nat.one_pos, one_pow _⟩, L.one_mem⟩, by simp, ?_⟩
  intro c _ hc i
  rw [show i = 0 from Subsingleton.elim _ _]
  simpa only [Fin.sum_univ_one, one_mul] using hc

private theorem step_count {s m d : ℕ} (hd : 0 < d) (hsm : s ≤ m) (hms : m ≤ 2 * s) :
    ∃ t ≤ s, m ≤ s + t * d ∧ s + t * d ≤ m + d := by
  have hsd : s ≤ s * d := by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ d from hd)
  have hex : ∃ t : ℕ, m ≤ s + t * d := ⟨s, by omega⟩
  let t := Nat.find hex
  have ht : t ≤ s := Nat.find_min' hex (by omega : m ≤ s + s * d)
  refine ⟨t, ht, Nat.find_spec hex, ?_⟩
  by_cases hz : t = 0
  · rw [hz, zero_mul]
    omega
  have hprev : s + (t - 1) * d < m :=
    Nat.lt_of_not_ge (Nat.find_min hex (show t - 1 < t by omega))
  have hmul : (t - 1) * d + d = t * d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- For every fixed cyclotomic conductor, each sufficiently large length can
be reached from above with a bounded additive excess. The sum stays equal to
one and all directions are independent over the full coefficient field B n. -/
theorem exists_directions {n : ℕ} (hn : 0 < n) :
    ∃ C M : ℕ, ∀ m ≥ M, ∃ l : ℕ, m ≤ l ∧ l ≤ m + C ∧
      ∃ a : Fin l → ℂ, (∀ i, IsRoot (a i)) ∧
        (∑ i, a i) = 1 ∧ LinearIndependent (B n) a := by
  obtain ⟨p, hpl, hp⟩ := Nat.exists_infinite_primes (n + 3)
  have hnd : ¬p ∣ n := Nat.not_dvd_of_pos_of_lt hn (by omega)
  have hnP := Nat.mul_pos hn hp.pos
  refine ⟨p - 2, 2 * (n * p + 1), ?_⟩
  intro m hm
  obtain ⟨q, hq, hql, hqu⟩ := Nat.exists_prime_lt_and_le_two_mul ((m + 1) / 2) (by omega)
  have hqd : ¬q ∣ n * p := Nat.not_dvd_of_pos_of_lt hnP (by omega)
  obtain ⟨a, ha, hs, hi⟩ := prime_family hnP hq hqd
  obtain ⟨t, ht, hlow, hupp⟩ := step_count (d := p - 2) (s := q - 1) (m := m)
    (by omega) (by omega) (by omega)
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Finset.univ : Finset (Fin (q - 1))).card by simpa using ht)
  let d : Fin (q - 1) → ℕ := fun i => 1 + if i ∈ T then p - 2 else 0
  have hd : (∑ i, d i) = q - 1 + t * (p - 2) := by
    dsimp only [d]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp [hT]
  have hrow (i : Fin (q - 1)) :
      ∃ b : Fin (d i) → ℂ, (∀ j, IsRoot (b j) ∧ b j ∈ B (n * p)) ∧
        (∑ j, b j) = 1 ∧ Separate (B n) b := by
    by_cases h : i ∈ T
    · rw [show d i = p - 1 by dsimp only [d]; rw [ite_eq_left h]; omega]
      exact prime_family hn hp hnd
    · rw [show d i = 1 by simp [d, h]]
      exact one_family _ _
  choose b hb ht' hj using hrow
  refine ⟨∑ i, d i, hd.symm ▸ hlow, hd.symm ▸ hupp, ?_⟩
  exact refine_family (B_le_mul n p) (fun i => (ha i).1) hs hi d b hb ht' hj

/-- The two nontrivial third roots, with signs reversed, give the pair used
to fill a remainder of size one in the growth argument. -/
theorem exists_pair :
    ∃ a : Fin 2 → ℂ, (∀ i, IsRoot (a i)) ∧
      (∑ i, a i) = 1 ∧ LinearIndependent (B 1) a := by
  obtain ⟨a, ha, hs, hi⟩ := prime_family (n := 1) (p := 3)
    Nat.one_pos (by decide) (by decide)
  exact ⟨a, fun i => (ha i).1, hs, hi.independent⟩

end

end Unity.GrowthDirections
