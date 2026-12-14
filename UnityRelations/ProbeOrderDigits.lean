module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort

/-!
Prime digits in decreasing order. A prefix through p retains exactly the
prime coordinates at least p. The numerical labels serve only to put a
fixed order on each individual alphabet.
-/

@[expose] public section
noncomputable section

namespace Unity.ProbeOrder
open Unity.RoughConnected Finset
open scoped Classical

variable {m p q s : ℕ} {x y : ℂ}

def label (p : ℕ) (x : ℂ) : ℕ :=
  if h : ∃ i : ℕ, Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ i = x
  then Nat.find h else 0

private theorem label_spec (hp : 0 < p) (hx : x ^ p = 1) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ label p x = x := by
  let _ : NeZero p := ⟨hp.ne'⟩
  obtain ⟨i, _, hi⟩ := (Complex.isPrimitiveRoot_exp p hp.ne').eq_pow_of_pow_eq_one hx
  have h : ∃ i : ℕ, Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ i = x := ⟨i, hi⟩
  unfold label
  rw [dite_eq_left h]
  exact Nat.find_spec h

def digit (m p : ℕ) (x : ℂ) : ℕ :=
  if p ∈ m.primeFactors then label p (proj p (m / p) x) else 0

theorem digit_eq (h : p ∈ m.primeFactors → proj p (m / p) x = proj p (m / p) y) :
    digit m p x = digit m p y := by
  by_cases hp : p ∈ m.primeFactors
  · simp [digit, hp, h hp]
  · simp [digit, hp]

private theorem factor_coprime (hm : Squarefree m) (hp : p ∈ m.primeFactors) :
    p.Coprime (m / p) :=
  Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm ▸ hm)

private theorem factor_pow (hm : Squarefree m) (hp : p ∈ m.primeFactors) (hx : x ^ m = 1) :
    proj p (m / p) x ^ p = 1 :=
  proj_pow (factor_coprime hm hp) (by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)])

theorem proj_eq_of_digit (hm : Squarefree m) (hp : p ∈ m.primeFactors)
    (hx : x ^ m = 1) (hy : y ^ m = 1) (he : digit m p x = digit m p y) :
    proj p (m / p) x = proj p (m / p) y := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  simp only [digit, hp, ↓reduceIte] at he
  exact (label_spec hpos (factor_pow hm hp hx)).symm.trans
    (he ▸ label_spec hpos (factor_pow hm hp hy))

abbrev Key (m : ℕ) := Colex (Fin (m + 1) → ℕ)

def pref (m p : ℕ) (x : ℂ) : Key m :=
  toColex fun j => if p ≤ j.val then digit m j.val x else 0

theorem pref_eq_iff : pref m p x = pref m p y ↔
    ∀ q : ℕ, p ≤ q → digit m q x = digit m q y := by
  constructor
  · intro h q hp
    by_cases hq : q ≤ m
    · have hh := congrFun (congrArg ofColex h) (⟨q, by omega⟩ : Fin (m + 1))
      simpa [pref, hp] using hh
    · apply digit_eq
      intro h
      exact (hq (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp h).2.2) (Nat.dvd_of_mem_primeFactors h))).elim
  · intro h
    apply congrArg toColex
    funext j
    by_cases hq : p ≤ j.val
    · simp [hq, h _ hq]
    · simp [hq]

theorem higher (h : pref m p x = pref m p y) (hp : p ≤ q) :
    pref m q x = pref m q y :=
  pref_eq_iff.mpr fun j hj => pref_eq_iff.mp h j (hp.trans hj)

theorem pref_end (m : ℕ) (x y : ℂ) : pref m (m + 1) x = pref m (m + 1) y := by
  apply congrArg toColex
  funext j
  simp [Nat.not_le.mpr j.isLt]

theorem pref_inj (hm : Squarefree m) (hx : x ^ m = 1) (hy : y ^ m = 1)
    (he : pref m 1 x = pref m 1 y) : x = y := by
  have hu : (x / y) ^ m = 1 := by rw [div_pow, hx, hy, div_one]
  have hny : y ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne_zero] at hy
    exact zero_ne_one hy
  apply (div_eq_one_iff_eq hny).mp
  apply orderOf_eq_one_iff.mp
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpm := hpd.trans (orderOf_dvd_of_pow_eq_one hu)
  have hp' := hp.mem_primeFactors hpm hm.ne_zero
  have hc := factor_coprime hm hp'
  have he' := proj_eq_of_digit hm hp' hx hy (pref_eq_iff.mp he p hp.pos)
  have hny' : proj p (m / p) y ≠ 0 := pow_ne_zero _ hny
  have hz : (x / y) ^ (p * (m / p)) = 1 := by rwa [Nat.mul_div_cancel' hpm]
  have hq := proj_mul_proj hc hz
  rw [proj_div p, he', div_self hny', one_mul] at hq
  have hpow := proj_pow_right hc hz
  rw [hq] at hpow
  exact hp.coprime_iff_not_dvd.mp hc (hpd.trans (orderOf_dvd_of_pow_eq_one hpow))

private theorem pref_le (h : pref m 1 x ≤ pref m 1 y) (hp : 1 ≤ p) :
    pref m p x ≤ pref m p y := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨i, hi, hiy⟩ := hlt
  change (if p ≤ i.val then digit m i.val y else 0) < (if p ≤ i.val then digit m i.val x else 0) at hiy
  have hpi : p ≤ i.val := by
    by_contra hpi
    simp [hpi] at hiy
  apply not_lt_of_ge h
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    have hpj : p ≤ j.val := hpi.trans (Fin.le_of_lt hj)
    have hk := hi j hj
    change (if p ≤ j.val then digit m j.val y else 0) = (if p ≤ j.val then digit m j.val x else 0) at hk
    change (if 1 ≤ j.val then digit m j.val y else 0) = (if 1 ≤ j.val then digit m j.val x else 0)
    simpa [hpj, hp.trans hpj] using hk
  · change (if 1 ≤ i.val then digit m i.val y else 0) < (if 1 ≤ i.val then digit m i.val x else 0)
    simpa [hpi, hp.trans hpi] using hiy

/-- The ordered presentation of a support. -/
structure Sorted (m : ℕ) (z : Fin s → ℂ) : Prop where
  one : 1 ∈ univ.image z
  root : ∀ i, z i ^ m = 1
  inj : Function.Injective z
  mono : ∀ p, 1 ≤ p → Monotone (fun i => pref m p (z i))

theorem sort (hm : Squarefree m) (S : Finset ℂ) (h1 : 1 ∈ S)
    (hr : ∀ x ∈ S, x ^ m = 1) (hs : S.card = s) :
    ∃ z : Fin s → ℂ, Sorted m z ∧ univ.image z = S := by
  have hi : Set.InjOn (pref m 1) (S : Set ℂ) :=
    fun _ hx _ hy => pref_inj hm (hr _ hx) (hr _ hy)
  let T := S.image (pref m 1)
  have ht : T.card = s := (card_image_of_injOn hi).trans hs
  let e := T.orderEmbOfFin ht
  have he (i) : ∃ x ∈ S, pref m 1 x = e i := mem_image.mp (T.orderEmbOfFin_mem ht i)
  choose z hz hze using he
  have hinj : Function.Injective z := by
    intro i j h
    apply e.injective
    rw [← hze, ← hze, h]
  have hS : univ.image z = S := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i _ => hz i)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hs]
  refine ⟨z, ⟨by rwa [hS], fun i => hr _ (hz i), hinj, ?_⟩, hS⟩
  intro p hp i j hij
  apply pref_le _ hp
  rw [hze, hze]
  exact e.monotone hij

end Unity.ProbeOrder
