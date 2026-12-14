module

public import UnityRelations.FieldAxesDegree

/-!
Prime rows on adjoining roots of unity to a coefficient field.

We compare the representatives of an arbitrary slice to powers of a primitive
root. At a new prime the relation with every coefficient one forces the row
factors in this comparison to agree.
-/

@[expose] public section
noncomputable section

namespace Unity.FieldAxes

open Unity.CyclotomicSlice


private theorem sum_pow_eq_zero {D : IntermediateField ℚ ℂ} {d : ℕ} {z : ℂ}
    (hd : (minpoly D z).natDegree = d)
    (y : Fin d → ℂ) (hy : ∀ i, y i ∈ D) :
    (∑ i, z ^ i.val * y i) = 0 ↔ ∀ i, y i = 0 := by
  have hli : LinearIndependent D (fun i : Fin d => z ^ i.val) := by
    rw [← hd]
    exact linearIndependent_pow z
  let c : Fin d → D := fun i => ⟨y i, hy i⟩
  constructor
  · intro h i
    have hs : ∑ j, c j • z ^ j.val = 0 := by
      simpa only [IntermediateField.smul_def, smul_eq_mul, c, mul_comm] using h
    exact congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hli c hs) i)
  · intro h
    simp [h]

private theorem sum_pow_const {D : IntermediateField ℚ ℂ} {p : ℕ} {z : ℂ}
    (hp : 1 < p) (hz : IsPrimitiveRoot z p)
    (hd : (minpoly D z).natDegree = p - 1)
    (y : Fin p → ℂ) (hy : ∀ i, y i ∈ D) :
    (∑ i, z ^ i.val * y i) = 0 ↔ ∀ i j, y i = y j := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero 1 hp)
  | succ d =>
    have hd' : (minpoly D z).natDegree = d := hd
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
    have hc (i : Fin d) : y i.castSucc - c ∈ D :=
      D.sub_mem (hy _) (hy _)
    rw [← hshift, sum_pow_eq_zero hd' _ hc]
    constructor
    · intro h
      have hall (i : Fin (d + 1)) : y i = c := by
        refine Fin.lastCases ?_ ?_ i
        · rfl
        · exact fun j => sub_eq_zero.mp (h j)
      exact fun i j => (hall i).trans (hall j).symm
    · exact fun h i => sub_eq_zero.mpr (h _ _)

private theorem factor_rows {n p : ℕ} (S : Slice n p) (hp : 0 < p)
    {z : ℂ} (hz : z ≠ 0) (h : IsPrimitiveRoot (z ^ n) p) :
    ∃ (e : Fin p ≃ Fin p) (x : Fin p → ℂ), (∀ i, x i ^ n = 1) ∧
      ∀ i, S.u i = z ^ (e i).val * x i := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hrow (i : Fin p) : (S.u i ^ n) ^ p = 1 := by
    let one : R n := ⟨1, one_pow n⟩
    have ht := (S.e (i, one)).property
    rw [S.coe_e, show (one : ℂ) = 1 from rfl, mul_one, pow_mul] at ht
    exact ht
  have hindex (i : Fin p) : ∃ j : Fin p, (z ^ n) ^ j.val = S.u i ^ n := by
    obtain ⟨j, hj, hji⟩ := h.eq_pow_of_pow_eq_one (hrow i)
    exact ⟨⟨j, hj⟩, hji⟩
  let f (i : Fin p) := (hindex i).choose
  let x (i : Fin p) := S.u i / z ^ (f i).val
  have hx (i) : x i ^ n = 1 := by
    have hfi : (z ^ n) ^ (f i).val = S.u i ^ n := (hindex i).choose_spec
    unfold x
    rw [div_pow, pow_right_comm z, ← hfi, div_self (pow_ne_zero _ (pow_ne_zero n hz))]
  have hu (i) : S.u i = z ^ (f i).val * x i := (mul_div_cancel₀ _ (pow_ne_zero _ hz)).symm
  have hf : Function.Injective f := by
    intro i j hij
    have he : S.e (i, ⟨x j, hx j⟩) = S.e (j, ⟨x i, hx i⟩) := by
      apply Subtype.ext
      rw [S.coe_e, S.coe_e]
      change S.u i * x j = S.u j * x i
      rw [hu i, hu j, hij, mul_assoc, mul_assoc, mul_comm (x j)]
    exact congrArg Prod.fst (S.e.injective he)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), x, hx, hu⟩

private theorem sum_reindex {p : ℕ} {z : ℂ} (e : Fin p ≃ Fin p)
    {u x : Fin p → ℂ} (hu : ∀ i, u i = z ^ (e i).val * x i)
    (y : Fin p → ℂ) :
    (∑ i, u i * y i) = ∑ j, z ^ j.val * (x (e.symm j) * y (e.symm j)) := by
  rw [← Equiv.sum_comp e.symm]
  simp only [hu, e.apply_symm_apply, mul_assoc]

private theorem nz_of_pow {n : ℕ} (hn : 0 < n) {x : ℂ} (hx : x ^ n = 1) : x ≠ 0 := by
  intro h
  rw [h, zero_pow hn.ne'] at hx
  exact zero_ne_one hx

/-- At a repeated prime all row sums vanish independently, even after adjoining
the allowed coefficient field. -/
theorem sum_dvd {E : IntermediateField ℚ ℂ} {c M n p : ℕ}
    (S : Slice n p) (hE : E ⊓ F M ≤ F c) (hn : 0 < n) (hp : p.Prime)
    (hcn : c ∣ n) (hM : n * p ∣ M) (h : p ∣ n)
    (y : Fin p → ℂ) (hy : ∀ i, y i ∈ K E n) :
    (∑ i, S.u i * y i) = 0 ↔ ∀ i, y i = 0 := by
  have hnp := Nat.mul_pos hn hp.pos
  let z := Complex.exp (2 * Real.pi * Complex.I / (n * p : ℕ))
  have hz : IsPrimitiveRoot z (n * p) := Complex.isPrimitiveRoot_exp _ hnp.ne'
  have hz' : IsPrimitiveRoot (z ^ n) p := by
    have e := hz.pow_of_dvd hn.ne' (Nat.dvd_mul_right n p)
    rw [Nat.mul_div_cancel_left _ hn] at e
    exact e
  have hl := Nat.lcm_eq_right (Nat.dvd_mul_right n p)
  have hd : (minpoly (K E n) z).natDegree = p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
    rw [relative_degree hE hn hnp hcn (by rw [hl]; exact hM) hz, hl, Nat.mul_comm n p,
      Nat.totient_mul_of_dvd h, Nat.mul_comm]
  obtain ⟨e, x, hx, hu⟩ := factor_rows S hp.pos (hz.ne_zero hnp.ne') hz'
  have hm (j : Fin p) : x (e.symm j) * y (e.symm j) ∈ K E n :=
    (K E n).mul_mem (F_le_K E n (mem_F (hx _))) (hy _)
  rw [sum_reindex e hu, sum_pow_eq_zero hd _ hm]
  constructor
  · intro he i
    have hi := he (e i)
    rw [e.symm_apply_apply] at hi
    exact (mul_eq_zero_iff_left (nz_of_pow hn (hx i))).mp hi
  · intro he j
    rw [he, mul_zero]

/-- At a new prime the constant row vectors are the full kernel over the
enlarged coefficient field. -/
theorem sum_coprime {E : IntermediateField ℚ ℂ} {c M n p : ℕ}
    (S : Slice n p) (hE : E ⊓ F M ≤ F c) (hn : 0 < n) (hp : p.Prime)
    (hcn : c ∣ n) (hM : n * p ∣ M) (h : ¬ p ∣ n)
    (y : Fin p → ℂ) (hy : ∀ i, y i ∈ K E n) :
    (∑ i, S.u i * y i) = 0 ↔ ∀ i j, y i = y j := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  have hc : n.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
  have hd : (minpoly (K E n) z).natDegree = p - 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
    rw [relative_degree hE hn hp.pos hcn (by rw [hc.lcm_eq_mul]; exact hM) hz,
      hc.lcm_eq_mul, Nat.mul_comm n p, Nat.totient_mul_of_prime_of_not_dvd hp h, Nat.mul_comm]
  obtain ⟨e, x, hx, hu⟩ := factor_rows S hp.pos (hz.ne_zero hp.ne_zero)
    (hz.pow_of_coprime n hc)
  have htrans (v : Fin p → ℂ) (hv : ∀ i, v i ∈ K E n) :
      (∑ i, S.u i * v i) = 0 ↔ ∀ i j, x i * v i = x j * v j := by
    have hm (j : Fin p) : x (e.symm j) * v (e.symm j) ∈ K E n :=
      (K E n).mul_mem (F_le_K E n (mem_F (hx _))) (hv _)
    rw [sum_reindex e hu, sum_pow_const hp.one_lt hz hd _ hm]
    constructor
    · intro he i j
      simpa only [e.symm_apply_apply] using he (e i) (e j)
    · exact fun he i j => he _ _
  have hone := (S.sum_coprime h (fun _ => 1) (fun _ => (B n).one_mem)).mpr
    (fun _ _ => rfl)
  have heq : ∀ i j, x i = x j := by
    simpa only [mul_one] using (htrans (fun _ => 1) (fun _ => (K E n).one_mem)).mp hone
  rw [htrans y hy]
  constructor
  · intro hxy i j
    exact mul_left_cancel₀ (nz_of_pow hn (hx i)) (by rw [hxy i j, heq i j])
  · intro he i j
    rw [he i j, heq i j]

end Unity.FieldAxes
