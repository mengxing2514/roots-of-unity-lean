module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Transferring a colouring along a tensor product

The low and high columns lie in rational vector spaces.  An injective
linear map out of their tensor product represents multiplication in the
compositum.  The inputs below include the separating tests on the low columns
and the assertion that every bounded high relation meets every label.
-/

namespace Unity.ColourTransfer

open scoped TensorProduct

variable {L G T J C : Type*}
variable {U V W : Type*}
variable [AddCommGroup U] [Module ℚ U]
variable [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup W] [Module ℚ W]

/-- A family of rational tests with integral values on the low columns.
Each test is supported on at most `2 ^ k` columns. -/
structure Tests (u : L → U) (J : Type*) (k : ℕ) where
  form : J → U →ₗ[ℚ] ℚ
  weight : J → L → ℤ
  eval : ∀ j x, form j (u x) = (weight j x : ℚ)
  small : ∀ j x, |weight j x| ≤ 1
  box : J → Finset L
  vanishes : ∀ j x, x ∉ box j → weight j x = 0
  box_card : ∀ j, (box j).card ≤ 2 ^ k
  separates : ∀ v : U, (∀ j, form j v = 0) → v = 0

/-- A nonzero integer relation of height at most `M` meets every label. -/
def Hits [Fintype G] (M : ℕ) (v : G → V) (label : G → T) : Prop :=
  ∀ b : G → ℤ, (∀ g, |b g| ≤ (M : ℤ)) →
    (∑ g, (b g : ℚ) • v g) = 0 → (∃ g, b g ≠ 0) →
    ∀ t : T, ∃ g, label g = t ∧ b g ≠ 0

/-- Only columns in `S` may carry a nonzero coefficient. -/
def BoundedIndependent {I : Type*} [Fintype I] (H : ℕ)
    (u : I → U) (S : Set I) : Prop :=
  ∀ c : I → ℤ, (∀ i, |c i| ≤ (H : ℤ)) →
    (∀ i, i ∉ S → c i = 0) → (∑ i, (c i : ℚ) • u i) = 0 →
    ∀ i, c i = 0

variable [Fintype L] [Fintype G] {u : L → U} {v : G → V}
variable {k H M : ℕ} {label : G → T}

/-- The high coefficient after applying one low test. -/
def tested (test : Tests u J k) (j : J) (c : L → ℤ) : ℤ :=
  ∑ x, c x * test.weight j x

theorem tested_height (test : Tests u J k) (j : J)
    (c : L → ℤ) (hc : ∀ x, |c x| ≤ (H : ℤ)) :
    |tested test j c| ≤ ((2 ^ k * H : ℕ) : ℤ) := by
  classical
  have hs : tested test j c = ∑ x ∈ test.box j, c x * test.weight j x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [test.vanishes j x hx, mul_zero]
  rw [hs]
  calc
    _ ≤ ∑ x ∈ test.box j, |c x * test.weight j x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (test.box j).card • (H : ℤ) := by
      apply Finset.sum_le_card_nsmul
      intro x _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (test.small j x)).trans (hc x)
    _ ≤ _ := by
      rw [nsmul_eq_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (test.box_card j))
        (Int.natCast_nonneg _)

theorem tested_eq_apply (test : Tests u J k) (j : J) (c : L → ℤ) :
    (tested test j c : ℚ) = test.form j (∑ x, (c x : ℚ) • u x) := by
  simp only [tested, Int.cast_sum, Int.cast_mul, map_sum, map_smul,
    test.eval, smul_eq_mul]

theorem Hits.zero_of_missed (hh : Hits M v label) (b : G → ℤ)
    (hb : ∀ g, |b g| ≤ (M : ℤ)) (heq : (∑ g, (b g : ℚ) • v g) = 0)
    (t : T) (hmiss : ∀ g, label g = t → b g = 0) : ∀ g, b g = 0 := by
  intro g
  by_contra h
  obtain ⟨g', hg', hne⟩ := hh b hb heq ⟨g, h⟩ t
  exact hne (hmiss g' hg')

/-- A map on the low factor turns the tensor relation into a scalar
relation on the high columns. -/
theorem tested_relation (test : Tests u J k) (j : J) (c : G → L → ℤ)
    (heq : (∑ g, ∑ x, (c g x : ℚ) • (u x ⊗ₜ[ℚ] v g)) = 0) :
    (∑ g, (tested test j (c g) : ℚ) • v g) = 0 := by
  let F : U ⊗[ℚ] V →ₗ[ℚ] V :=
    TensorProduct.lift ((test.form j).smulRight (LinearMap.id : V →ₗ[ℚ] V))
  have h := congrArg F heq
  simpa only [F, map_sum, map_smul, map_zero, TensorProduct.lift.tmul,
    LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.id_apply,
    test.eval, smul_smul, tested, Int.cast_sum, Int.cast_mul, Finset.sum_smul] using h

theorem zero_on_independent_class {S : Set L} (hS : LinearIndepOn ℚ u S)
    (c : L → ℤ) (hout : ∀ x, x ∉ S → c x = 0)
    (heq : (∑ x, (c x : ℚ) • u x) = 0) : ∀ x, c x = 0 := by
  classical
  have hsum : (∑ x : S, (c x : ℚ) • u x) = 0 := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S)
      (fun x => (c x : ℚ) • u x)
    have hrest : (∑ x : {x // x ∉ S}, (c x : ℚ) • u x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [hout x x.property]
    rw [hrest, add_zero] at hsplit
    exact hsplit.trans heq
  intro x
  by_cases hx : x ∈ S
  · have hli : LinearIndependent ℚ (fun y : S => u y) := hS
    exact Int.cast_eq_zero.mp
      (Fintype.linearIndependent_iff.mp hli (fun y => (c y : ℚ)) hsum ⟨x, hx⟩)
  · exact hout x hx

/-- For one output colour, each low test misses that colour on some label.
Injectivity of `join` is the only disjointness hypothesis on the two factors. -/
theorem transfer (join : U ⊗[ℚ] V →ₗ[ℚ] W) (hinj : Function.Injective join)
    (test : Tests u J k) (hh : Hits (2 ^ k * H) v label)
    (colour : T → L → C) (a : C)
    (hlow : ∀ t, LinearIndepOn ℚ u {x | colour t x = a})
    (hmiss : ∀ j, ∃ t, ∀ x ∈ test.box j, colour t x ≠ a) :
    BoundedIndependent H (fun p : G × L => join (u p.2 ⊗ₜ[ℚ] v p.1))
      {p | colour (label p.1) p.2 = a} := by
  intro c hc hout heq
  rw [Fintype.sum_prod_type] at heq
  have ht : (∑ g, ∑ x, (c (g, x) : ℚ) • (u x ⊗ₜ[ℚ] v g)) = 0 := by
    apply hinj
    simpa only [map_sum, map_smul, map_zero] using heq
  have hzero : ∀ j g, tested test j (fun x => c (g, x)) = 0 := by
    intro j
    obtain ⟨t, htmiss⟩ := hmiss j
    apply hh.zero_of_missed _ (fun g => tested_height test j _ (fun x => hc (g, x)))
      (tested_relation test j (fun g x => c (g, x)) ht) t
    intro g hgt
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ test.box j
    · have hca : colour (label g) x ≠ a := hgt.symm ▸ htmiss x hx
      simp only [hout (g, x) hca, zero_mul]
    · rw [test.vanishes j x hx, mul_zero]
  rintro ⟨g, x⟩
  apply zero_on_independent_class (hlow (label g)) (fun i => c (g, i))
    (fun i hi => hout (g, i) hi) _ x
  apply test.separates
  intro j
  rw [← tested_eq_apply test j (fun i => c (g, i)), hzero j g, Int.cast_zero]

omit [Fintype L] in
/-- A permutation of the low columns induced by a linear equivalence
preserves independence of a colour class. -/
theorem shifted_independent (base : L → C) (a : C)
    (hi : LinearIndepOn ℚ u {x | base x = a})
    (shift : L ≃ L) (act : U ≃ₗ[ℚ] U)
    (hact : ∀ x, act (u x) = u (shift x)) :
    LinearIndepOn ℚ u {x | base (shift.symm x) = a} := by
  let f : {x // base (shift.symm x) = a} → {x // base x = a} :=
    fun x => ⟨shift.symm x, x.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact shift.symm.injective (congrArg Subtype.val hxy)
  have hli : LinearIndependent ℚ (fun x : {x // base x = a} => u x) := hi
  have hmap := (hli.comp f hf).map' act.toLinearMap
    (LinearMap.ker_eq_bot.mpr act.injective)
  simp only [Function.comp_def, f, LinearEquiv.coe_coe, hact,
    Equiv.apply_symm_apply] at hmap
  exact hmap

/-- The two reserved rectangles in the construction may be arbitrary sets here.
Every test box must be covered by some translate of each reserved set.
For each colour we use a translate of the opposite rectangle. -/
theorem two_colour (join : U ⊗[ℚ] V →ₗ[ℚ] W) (hinj : Function.Injective join)
    (test : Tests u J k) (hh : Hits (2 ^ k * H) v label)
    (base : L → Bool) (rect : Bool → Set L)
    (hlow : ∀ a, LinearIndepOn ℚ u {x | base x = a})
    (hrect : ∀ a, ∀ x ∈ rect a, base x = a)
    (shift : T → L ≃ L) (act : T → U ≃ₗ[ℚ] U)
    (hact : ∀ t x, act t (u x) = u (shift t x))
    (hcover : ∀ j a, ∃ t, ∀ x ∈ test.box j, (shift t).symm x ∈ rect a) :
    ∀ a : Bool, BoundedIndependent H
      (fun p : G × L => join (u p.2 ⊗ₜ[ℚ] v p.1))
      {p | base ((shift (label p.1)).symm p.2) = a} := by
  intro a
  apply transfer join hinj test hh (fun t x => base ((shift t).symm x)) a
  · intro t
    exact shifted_independent base a (hlow a) (shift t) (act t) (hact t)
  · intro j
    obtain ⟨t, ht⟩ := hcover j (!a)
    refine ⟨t, ?_⟩
    intro x hx
    rw [hrect (!a) _ (ht x hx)]
    cases a <;> decide

end Unity.ColourTransfer
