module

public import UnityRelations.CyclotomicSliceDefs
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Split the complex roots of order dividing `n * p` over the field of the `n`th roots.
A primitive `p`th root suffices when the prime is new. For a repeated prime
we take a primitive `(n * p)`th root instead.
-/

@[expose] public section
noncomputable section
open scoped BigOperators IntermediateField
open IntermediateField
namespace Unity.CyclotomicSlice

private abbrev base (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z : ℂ | z ^ n = 1}

private theorem base_cyclotomic {n : ℕ} (hn : 0 < n) :
    IsCyclotomicExtension {n} ℚ (base n) := by
  have h := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    {n} ℚ ℂ (fun m _ hm => ⟨_, Complex.isPrimitiveRoot_exp m hm⟩)
  have he : {z : ℂ | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ z ^ m = 1} = {z : ℂ | z ^ n = 1} := by
    ext z
    simp [hn.ne']
  rw [he] at h
  exact h

/-- Adjoining a primitive root combines the conductors by least common multiple. -/
private theorem relative_degree {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {z : ℂ} (hz : IsPrimitiveRoot z m) :
    n.totient * (minpoly (base n) z).natDegree = (n.lcm m).totient := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (n.lcm m) := ⟨(Nat.lcm_pos hn hm).ne'⟩
  let _ : IsCyclotomicExtension {n} ℚ (base n) := base_cyclotomic hn
  let _ : IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {z}) :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hI : IsIntegral (base n) z := (hz.isIntegral hm).tower_top
  have h1 : Module.finrank ℚ (base n) = n.totient :=
    IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat hn)
  have hsup := IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ n m
    (base n) (IntermediateField.adjoin ℚ {z})
  rw [← h1, ← IntermediateField.adjoin.finrank hI, Module.finrank_mul_finrank]
  change Module.finrank ℚ ((IntermediateField.adjoin (base n) {z}).restrictScalars ℚ) = _
  rw [IntermediateField.restrictScalars_adjoin_eq_sup]
  exact IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hn hm))

/-- Index a root by its n-th power and its quotient by the chosen representative. -/
private theorem root_split {n p : ℕ} (hp : 0 < p) {z : ℂ}
    (hz : z ≠ 0) (h : IsPrimitiveRoot (z ^ n) p) :
    ∃ e : (Fin p × R n) ≃ R (n * p),
      ∀ i x, (e (i, x) : ℂ) = z ^ i.val * (x : ℂ) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hpow (i : Fin p) (x : R n) : (z ^ i.val * (x : ℂ)) ^ n = (z ^ n) ^ i.val := by
    rw [mul_pow, x.property, mul_one, pow_right_comm]
  let f : Fin p × R n → R (n * p) := fun a =>
    ⟨z ^ a.1.val * (a.2 : ℂ), by
      rw [pow_mul, hpow, pow_right_comm, h.pow_eq_one, one_pow]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ he
      have hxy : z ^ i.val * (x : ℂ) = z ^ j.val * (y : ℂ) := congrArg Subtype.val he
      have heq := congrArg (fun w : ℂ => w ^ n) hxy
      rw [hpow, hpow] at heq
      have hij : i = j := Fin.ext (h.pow_inj i.isLt j.isLt heq)
      subst j
      have hxy' : x = y := Subtype.ext (mul_left_cancel₀ (pow_ne_zero i.val hz) hxy)
      subst y
      rfl
    · intro x
      have hx : ((x : ℂ) ^ n) ^ p = 1 := by rw [← pow_mul, x.property]
      obtain ⟨i, hi, hiz⟩ := h.eq_pow_of_pow_eq_one hx
      have hx' : ((x : ℂ) / z ^ i) ^ n = 1 := by
        rw [div_pow, pow_right_comm z, ← hiz, div_self (pow_ne_zero _ (pow_ne_zero n hz))]
      refine ⟨(⟨i, hi⟩, ⟨_, hx'⟩), Subtype.ext ?_⟩
      exact mul_div_cancel₀ _ (pow_ne_zero i hz)
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

/-- The first powers up to the relative degree are independent over the base field. -/
private theorem sum_pow_eq_zero {n d : ℕ} {z : ℂ}
    (hd : (minpoly (base n) z).natDegree = d)
    (y : Fin d → ℂ) (hy : ∀ i, y i ∈ B n) :
    (∑ i, z ^ i.val * y i) = 0 ↔ ∀ i, y i = 0 := by
  have hli : LinearIndependent (base n) (fun i : Fin d => z ^ i.val) := by
    rw [← hd]
    exact linearIndependent_pow z
  let c : Fin d → base n := fun i => ⟨y i, hy i⟩
  constructor
  · intro h i
    have hs : ∑ j, c j • z ^ j.val = 0 := by
      simpa only [IntermediateField.smul_def, smul_eq_mul, c, mul_comm] using h
    exact congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hli c hs) i)
  · intro h
    simp [h]

/-- Subtract the last coefficient and apply independence to the remaining powers. -/
private theorem sum_pow_const {n p : ℕ} {z : ℂ}
    (hp : 1 < p) (hz : IsPrimitiveRoot z p)
    (hd : (minpoly (base n) z).natDegree = p - 1)
    (y : Fin p → ℂ) (hy : ∀ i, y i ∈ B n) :
    (∑ i, z ^ i.val * y i) = 0 ↔ ∀ i j, y i = y j := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero 1 hp)
  | succ d =>
    have hd' : (minpoly (base n) z).natDegree = d := hd
    have hgeom : ∑ i : Fin (d + 1), z ^ i.val = 0 :=
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i) _).trans (hz.geom_sum_eq_zero hp)
    let c := y (Fin.last d)
    have hshift : (∑ i : Fin d, z ^ i.val * (y i.castSucc - c)) =
        ∑ i, z ^ i.val * y i := by
      calc
        _ = ∑ i : Fin (d + 1), z ^ i.val * (y i - c) := by
          rw [Fin.sum_univ_castSucc]
          simp [c]
        _ = _ := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hgeom,
            zero_mul, sub_zero]
    have hc (i : Fin d) : y i.castSucc - c ∈ B n :=
      (B n).sub_mem (hy _) (hy _)
    rw [← hshift, sum_pow_eq_zero hd' _ hc]
    constructor
    · intro h
      have hall (i : Fin (d + 1)) : y i = c := by
        refine Fin.lastCases ?_ ?_ i
        · rfl
        · exact fun j => sub_eq_zero.mp (h j)
      exact fun i j => (hall i).trans (hall j).symm
    · exact fun h i => sub_eq_zero.mpr (h _ _)

/-- Splitting into rows indexed by a prime gives the constant kernel for a new
prime, and the zero kernel for a repeated prime. -/
theorem nonempty_slice {n p : ℕ} (hn : 0 < n) (hp : p.Prime) : Nonempty (Slice n p) := by
  apply Nonempty.intro
  classical
  by_cases h : p ∣ n
  · have hnp := Nat.mul_pos hn hp.pos
    let z := Complex.exp (2 * Real.pi * Complex.I / (n * p : ℕ))
    have hz : IsPrimitiveRoot z (n * p) := Complex.isPrimitiveRoot_exp _ hnp.ne'
    have hz' : IsPrimitiveRoot (z ^ n) p := by
      have e := hz.pow_of_dvd hn.ne' (Nat.dvd_mul_right n p)
      rw [Nat.mul_div_cancel_left _ hn] at e
      exact e
    have hd : (minpoly (base n) z).natDegree = p := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
      rw [relative_degree hn hnp hz, Nat.lcm_eq_right (Nat.dvd_mul_right n p),
        Nat.mul_comm n p, Nat.totient_mul_of_dvd h, Nat.mul_comm]
    let e := root_split hp.pos (hz.ne_zero hnp.ne') hz'
    exact ⟨fun i => z ^ i.val, e.choose, e.choose_spec, fun h' => (h' h).elim,
      fun _ y hy => sum_pow_eq_zero hd y hy⟩
  · let z := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
    have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
    have hd : (minpoly (base n) z).natDegree = p - 1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
      rw [relative_degree hn hp.pos hz, hcop.lcm_eq_mul, Nat.mul_comm n p,
        Nat.totient_mul_of_prime_of_not_dvd hp h, Nat.mul_comm]
    let e := root_split hp.pos (hz.ne_zero hp.ne_zero) (hz.pow_of_coprime n hcop)
    exact ⟨fun i => z ^ i.val, e.choose, e.choose_spec,
      fun _ y hy => sum_pow_const hp.one_lt hz hd y hy, fun h' => (h h').elim⟩

/-- A choice of the prime row decomposition. -/
def slice {n p : ℕ} (hn : 0 < n) (hp : p.Prime) : Slice n p :=
  Classical.choice (nonempty_slice hn hp)

end Unity.CyclotomicSlice
