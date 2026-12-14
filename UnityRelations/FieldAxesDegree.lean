module

public import UnityRelations.CyclotomicSlice
public import Mathlib.Algebra.Polynomial.Lifts

/-!
The degree of a cyclotomic extension over a subfield of the complex numbers.

For a primitive root, its minimal polynomial over the coefficient field
splits as a product of linear factors with roots in the rational cyclotomic
field. Its coefficients thus lie in the intersection with that field.
This gives the relative degree without assuming that the coefficient
field is algebraic over the rationals.
-/

@[expose] public section
noncomputable section

namespace Unity.FieldAxes

open IntermediateField Polynomial Unity.CyclotomicSlice
open scoped IntermediateField


/-- The rational cyclotomic field of order `n` inside the complex numbers. -/
def F (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z : ℂ | z ^ n = 1}

@[simp] theorem F_toSubfield (n : ℕ) : (F n).toSubfield = B n := rfl

theorem mem_F {n : ℕ} {z : ℂ} (hz : z ^ n = 1) : z ∈ F n :=
  IntermediateField.subset_adjoin ℚ {x : ℂ | x ^ n = 1} hz

theorem F_mono {n m : ℕ} (h : n ∣ m) : F n ≤ F m := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (hz : z ^ n = 1)
  obtain ⟨t, rfl⟩ := h
  exact mem_F (by rw [pow_mul, hz, one_pow])

/-- The compositum with the coefficient field. -/
def K (E : IntermediateField ℚ ℂ) (n : ℕ) : IntermediateField ℚ ℂ := E ⊔ F n

theorem le_K (E : IntermediateField ℚ ℂ) (n : ℕ) : E ≤ K E n := le_sup_left

theorem F_le_K (E : IntermediateField ℚ ℂ) (n : ℕ) : F n ≤ K E n := le_sup_right

theorem K_mono (E : IntermediateField ℚ ℂ) {n m : ℕ} (h : n ∣ m) : K E n ≤ K E m :=
  sup_le_sup_left (F_mono h) E

private abbrev extn (E : IntermediateField ℚ ℂ) (n : ℕ) : IntermediateField E ℂ :=
  IntermediateField.adjoin E {z : ℂ | z ^ n = 1}

private theorem extn_eq (E : IntermediateField ℚ ℂ) (n : ℕ) :
    (extn E n).restrictScalars ℚ = K E n :=
  IntermediateField.restrictScalars_adjoin_eq_sup ℚ E _

private theorem degree_le_of_lift {A D : IntermediateField ℚ ℂ}
    {z : ℂ} (hz : IsIntegral A z)
    (h : (minpoly A z).map (algebraMap A ℂ) ∈ Polynomial.lifts (algebraMap D ℂ)) :
    (minpoly D z).natDegree ≤ (minpoly A z).natDegree := by
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic h ((minpoly.monic hz).map _)
  rw [Polynomial.natDegree_map] at hqd
  rw [← hqd]
  apply Polynomial.natDegree_le_of_dvd _ hqm.ne_zero
  apply minpoly.dvd
  rw [← Polynomial.eval_map_algebraMap, hq, Polynomial.eval_map_algebraMap, minpoly.aeval]

private theorem lifts_iff_mem {A : IntermediateField ℚ ℂ} {f : ℂ[X]} :
    f ∈ Polynomial.lifts (algebraMap A ℂ) ↔ ∀ i, f.coeff i ∈ A := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h i
    rw [← hx]
    exact x.property
  · exact fun h i => ⟨⟨_, h i⟩, rfl⟩

private theorem minpoly_lifts (E : IntermediateField ℚ ℂ)
    {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (minpoly E z).map (algebraMap E ℂ) ∈ Polynomial.lifts (algebraMap (F n) ℂ) := by
  let f := (minpoly E z).map (algebraMap E ℂ)
  have hz' : IsIntegral E z := (hz.isIntegral hn).tower_top
  have hm : f.Monic := (minpoly.monic hz').map _
  have hd : minpoly E z ∣ (X ^ n - C 1) := minpoly.dvd E z (by simp [hz.pow_eq_one])
  have hd' : f ∣ (X ^ n - C 1) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one, map_one] using Polynomial.map_dvd (algebraMap E ℂ) hd
  have hsplit := (X_pow_sub_one_splits hz).of_dvd (X_pow_sub_C_ne_zero hn 1) hd'
  change f ∈ _
  rw [hsplit.eq_prod_roots_of_monic hm, Polynomial.lifts_iff_liftsRing]
  apply Subring.multiset_prod_mem
  intro g hg
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hg
  have hr0 := (Polynomial.mem_roots hm.ne_zero).mp hr
  have hr1 : r ^ n = 1 := by
    have hd0 : Polynomial.eval r (X ^ n - C 1) = 0 := by
      obtain ⟨q, hq⟩ := hd'
      rw [hq, Polynomial.eval_mul, hr0.eq_zero, zero_mul]
    simpa [sub_eq_zero] using hd0
  apply Subring.sub_mem
  · exact (Polynomial.lifts_iff_liftsRing _ _).mp (X_mem_lifts _)
  · exact (Polynomial.lifts_iff_liftsRing _ _).mp
      (C_mem_lifts (algebraMap (F n) ℂ) ⟨r, mem_F hr1⟩)

/-- The minimal polynomial of a primitive root descends to the intersection of
the coefficient field and any cyclotomic field containing all its conjugates. -/
theorem minpoly_inf_degree (E : IntermediateField ℚ ℂ) {n M : ℕ}
    (hn : 0 < n) (h : n ∣ M) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (minpoly (↥(E ⊓ F M)) z).natDegree = (minpoly E z).natDegree := by
  apply le_antisymm
  · apply degree_le_of_lift (hz.isIntegral hn |>.tower_top)
    apply lifts_iff_mem.mpr
    intro i
    refine IntermediateField.mem_inf.mpr ⟨?_, F_mono h (lifts_iff_mem.mp (minpoly_lifts E hn hz) i)⟩
    rw [Polynomial.coeff_map]
    exact Subtype.property _
  · apply degree_le_of_lift (hz.isIntegral hn |>.tower_top)
    apply lifts_iff_mem.mpr
    intro i
    rw [Polynomial.coeff_map]
    exact (IntermediateField.mem_inf.mp (Subtype.property _)).1

private theorem cyclo (A : Type) [Field A] [Algebra A ℂ] {n : ℕ} (hn : 0 < n) :
    IsCyclotomicExtension {n} A (IntermediateField.adjoin A {z : ℂ | z ^ n = 1}) := by
  have h := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    {n} A ℂ (fun m _ hm => ⟨_, Complex.isPrimitiveRoot_exp m hm⟩)
  have he : {z : ℂ | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ z ^ m = 1} = {z : ℂ | z ^ n = 1} := by
    ext z
    simp [hn.ne']
  rw [he] at h
  exact h

theorem finrank_F {n : ℕ} (hn : 0 < n) : Module.finrank ℚ (F n) = n.totient := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : IsCyclotomicExtension {n} ℚ (F n) := cyclo ℚ hn
  exact IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat hn)

/-- Degree of the compositum over the coefficient field. -/
def degree (E : IntermediateField ℚ ℂ) (n : ℕ) :=
  Module.finrank E (IntermediateField.adjoin E {z : ℂ | z ^ n = 1})

theorem degree_eq_minpoly (E : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    degree E n = (minpoly E z).natDegree := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have he : extn E n = IntermediateField.adjoin E {z} :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n E ℂ _ hz).mp
      (cyclo E hn)
  change Module.finrank E (extn E n) = _
  rw [he]
  exact IntermediateField.adjoin.finrank (hz.isIntegral hn |>.tower_top)

theorem degree_inf (E : IntermediateField ℚ ℂ) {n M : ℕ} (hn : 0 < n) (h : n ∣ M) :
    degree (E ⊓ F M) n = degree E n := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [degree_eq_minpoly _ hn hz, degree_eq_minpoly E hn hz, minpoly_inf_degree E hn h hz]

private theorem degree_of_le (D : IntermediateField ℚ ℂ) {n : ℕ}
    (hn : 0 < n) (h : D ≤ F n) :
    Module.finrank ℚ D * degree D n = n.totient := by
  change Module.finrank ℚ D * Module.finrank D (extn D n) = _
  rw [Module.finrank_mul_finrank]
  change Module.finrank ℚ ((extn D n).restrictScalars ℚ) = _
  rw [extn_eq, K, sup_eq_right.mpr h, finrank_F hn]

theorem conductor_degree {E : IntermediateField ℚ ℂ} {c M n : ℕ}
    (hE : E ⊓ F M ≤ F c) (hn : 0 < n) (hcn : c ∣ n) (hnM : n ∣ M) :
    Module.finrank ℚ ↥(E ⊓ F M) * degree E n = n.totient := by
  rw [← degree_inf E hn hnM]
  exact degree_of_le _ hn (hE.trans (F_mono hcn))

private theorem degree_step (E : IntermediateField ℚ ℂ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    degree E n * (minpoly (K E n) z).natDegree = degree E (n.lcm m) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (n.lcm m) := ⟨(Nat.lcm_pos hn hm).ne'⟩
  let _ : IsCyclotomicExtension {n} E (extn E n) := cyclo E hn
  let _ : IsCyclotomicExtension {m} E (IntermediateField.adjoin E {z}) :=
    hz.intermediateField_adjoin_isCyclotomicExtension E
  have hs := IntermediateField.isCyclotomicExtension_lcm_sup E ℂ n m
    (extn E n) (IntermediateField.adjoin E {z})
  have h' : IsCyclotomicExtension {n.lcm m} E (extn E (n.lcm m)) :=
    cyclo E (Nat.lcm_pos hn hm)
  have he := IntermediateField.isCyclotomicExtension_eq {n.lcm m} E ℂ
    (extn E n ⊔ IntermediateField.adjoin E {z}) (extn E (n.lcm m))
  rw [← extn_eq]
  change Module.finrank E (extn E n) * (minpoly (extn E n) z).natDegree = _
  have hI : IsIntegral (extn E n) z := (hz.isIntegral hm).tower_top
  rw [← IntermediateField.adjoin.finrank hI, Module.finrank_mul_finrank]
  change Module.finrank E ((IntermediateField.adjoin (extn E n) {z}).restrictScalars E) = _
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, he]
  rfl

theorem relative_degree {E : IntermediateField ℚ ℂ} {c M n m : ℕ}
    (hE : E ⊓ F M ≤ F c) (hn : 0 < n) (hm : 0 < m) (hcn : c ∣ n)
    (hM : n.lcm m ∣ M) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    n.totient * (minpoly (K E n) z).natDegree = (n.lcm m).totient := by
  have h1 : n ∣ n.lcm m := Nat.dvd_lcm_left _ _
  rw [← conductor_degree hE hn hcn (h1.trans hM), Nat.mul_assoc, degree_step E hn hm hz]
  exact conductor_degree hE (Nat.lcm_pos hn hm) (hcn.trans h1) hM

/-- Restricting the ambient level preserves the conductor bound. -/
theorem conductor_of_dvd {E : IntermediateField ℚ ℂ} {c M n : ℕ}
    (hE : E ⊓ F M ≤ F c) (h : n ∣ M) : E ⊓ F n ≤ F c :=
  (inf_le_inf_left E (F_mono h)).trans hE

theorem K_K_of_dvd (E : IntermediateField ℚ ℂ) {n m : ℕ} (h : n ∣ m) :
    K (K E n) m = K E m := by
  unfold K
  rw [sup_assoc, sup_eq_right.mpr (F_mono h)]

end Unity.FieldAxes
