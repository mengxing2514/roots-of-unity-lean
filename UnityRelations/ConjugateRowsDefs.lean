module

public import UnityRelations.FieldAxesDegree
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Rational sums of roots of unity evaluated at all the conjugate embeddings.
The rows are indexed by units, with multiplication acting by composition.
-/

@[expose] public section
noncomputable section

namespace Unity.ConjugateRows
open Unity.FieldAxes Submodule

variable {m r : ℕ} [NeZero m]

theorem cyclotomic (m : ℕ) [NeZero m] : IsCyclotomicExtension {m} ℚ (F m) := by
  have h := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    {m} ℚ ℂ (fun n _ hn => ⟨_, Complex.isPrimitiveRoot_exp n hn⟩)
  have he : {z : ℂ | ∃ n ∈ ({m} : Set ℕ), n ≠ 0 ∧ z ^ n = 1} = {z : ℂ | z ^ m = 1} := by
    ext z
    simp [NeZero.ne m]
  rw [he] at h
  exact h

def aut (m : ℕ) [NeZero m] : (ZMod m)ˣ ≃* (F m ≃ₐ[ℚ] F m) :=
  let _ := cyclotomic m
  (IsCyclotomicExtension.autEquivPow (F m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))).symm

def sigma (a : (ZMod m)ˣ) : F m ≃ₐ[ℚ] F m := aut m a

theorem sigma_mul (a b : (ZMod m)ˣ) (x : F m) :
    sigma (a * b) x = sigma a (sigma b x) := by
  rw [sigma, map_mul]
  rfl

theorem sigma_root (a : (ZMod m)ˣ) {x : F m} (hx : x ^ m = 1) :
    sigma a x = x ^ (a : ZMod m).val := by
  let _ := cyclotomic m
  have h := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (F m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) (sigma a) hx
  unfold sigma aut at *
  rwa [MulEquiv.apply_symm_apply] at h

theorem sigma_coe_root (a : (ZMod m)ˣ) {x : F m} (hx : (x : ℂ) ^ m = 1) :
    (sigma a x : ℂ) = (x : ℂ) ^ (a : ZMod m).val := by
  have h : x ^ m = 1 := Subtype.ext (by simpa using hx)
  rw [sigma_root a h]
  simp

def matrix (x : Fin r → F m) : Matrix (ZMod m)ˣ (Fin r) ℂ :=
  Matrix.of fun a j => (sigma a (x j) : ℂ)

@[simp] theorem matrix_apply (x : Fin r → F m) (a : (ZMod m)ˣ) (j : Fin r) :
    matrix x a j = (sigma a (x j) : ℂ) := rfl

variable {ι : Type} [Fintype ι]

omit [NeZero m] in
theorem sum_mem (z : ι → ℂ) (hz : ∀ i, z i ^ m = 1) (c : ι → ℚ) :
    (∑ i, (c i : ℂ) * z i) ∈ F m := by
  exact (F m).sum_mem (fun i _ => (F m).mul_mem (by simp) (mem_F (hz i)))

theorem sum_eq (a : (ZMod m)ˣ) (z : ι → ℂ) (hz : ∀ i, z i ^ m = 1) (c : ι → ℚ)
    {y : F m} (he : (∑ i, (c i : ℂ) * z i) = (y : ℂ)) :
    (∑ i, (c i : ℂ) * z i ^ (a : ZMod m).val) = (sigma a y : ℂ) := by
  let w := fun i => (⟨z i, mem_F (hz i)⟩ : F m)
  have hy : (∑ i, (c i : F m) * w i) = y := Subtype.ext (by simpa [w] using he)
  rw [← hy, map_sum, IntermediateField.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_ratCast, IntermediateField.coe_mul, sigma_coe_root a (x := w i) (hz i)]
  simp [w]

/-- A single rational coordinate vector works at every conjugate embedding. -/
theorem exists_coords (x : Fin r → F m) (z : ι → ℂ) (hz : ∀ i, z i ^ m = 1) (c : ι → ℚ)
    (h : (∑ i, (c i : ℂ) * z i) ∈ span ℚ (Set.range (fun i => (x i : ℂ)))) :
    ∃ t : Fin r → ℚ, ∀ a : (ZMod m)ˣ, (∑ i, (c i : ℂ) * z i ^ (a : ZMod m).val) =
      ∑ j, (t j : ℂ) * matrix x a j := by
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  let y := ∑ j, (t j : F m) * x j
  have he : (∑ i, (c i : ℂ) * z i) = (y : ℂ) := by
    simpa [y, Rat.smul_def] using ht.symm
  refine ⟨t, fun a => ?_⟩
  rw [sum_eq a z hz c he]
  simp [y]

end Unity.ConjugateRows
