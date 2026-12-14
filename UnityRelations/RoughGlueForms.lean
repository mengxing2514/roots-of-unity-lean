module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear forms on the exceptional edges

Each coefficient in an independent rectangle is forced by the
coefficients of the exceptional edges.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughGlue
open Unity.RoughConnected Finset Module Submodule
open scoped Classical

variable {P Q S : Finset ℂ} {x y : ℂ}

def coordinate (P : Finset ℂ) (x : ℂ) : ℂ →ₗ[ℚ] ℚ :=
  if h : LinearIndepOn ℚ id (P : Set ℂ) ∧ x ∈ P then
    (Basis.extend h.1).coord ⟨x, h.1.subset_extend (Set.subset_univ _) h.2⟩
  else 0

theorem coordinate_apply (hi : LinearIndepOn ℚ id (P : Set ℂ))
    (hx : x ∈ P) (hy : y ∈ P) :
    coordinate P x y = if y = x then 1 else 0 := by
  let u : hi.extend (Set.subset_univ _) := ⟨x, hi.subset_extend _ hx⟩
  let v : hi.extend (Set.subset_univ _) := ⟨y, hi.subset_extend _ hy⟩
  rw [coordinate, dite_eq_left ⟨hi, hx⟩]
  change (Basis.extend hi).coord u y = _
  have hv : (Basis.extend hi) v = y := Basis.extend_apply_self hi v
  rw [Basis.coord_apply, ← hv, Basis.repr_self, Finsupp.single_apply, hv]
  simp only [Subtype.ext_iff, u, v]

def form (P Q : Finset ℂ) (x : ℂ) (q : Q) : ℚ := coordinate P x q.val

def test (Q : Finset ℂ) (b : ℂ → ℚ) : (Q → ℚ) →ₗ[ℚ] ℚ :=
  ∑ q : Q, b q.val • (LinearMap.proj q : (Q → ℚ) →ₗ[ℚ] ℚ)

theorem test_form (P Q : Finset ℂ) (x : ℂ) (b : ℂ → ℚ) :
    test Q b (form P Q x) = ∑ q ∈ Q, b q * coordinate P x q := by
  rw [test, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, form]
  exact (Finset.sum_subtype Q (p := fun q => q ∈ Q) (fun _ => Iff.rfl)
    (fun q => b q * coordinate P x q)).symm

theorem test_form_eq_zero_iff (hi : LinearIndepOn ℚ id (P : Set ℂ))
    (hq : Q = S \ P) {b : ℂ → ℚ} (hb : ∀ y ∈ S, b y ≠ 0)
    (hs : ∑ y ∈ S, (b y : ℂ) * y = 0) (hx : x ∈ P) :
    test Q b (form P Q x) = 0 ↔ x ∉ S := by
  subst Q
  have hsum : ∑ y ∈ S, b y * coordinate P x y = 0 := by
    have hr : ∑ y ∈ S, b y • y = (0 : ℂ) := by simpa only [Rat.smul_def] using hs
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (coordinate P x) hr
  have hpart : ∑ y ∈ S \ (S \ P), b y * coordinate P x y =
      if x ∈ S then b x else 0 := by
    calc
      _ = ∑ y ∈ S \ (S \ P), if y = x then b y else 0 := by
        apply sum_congr rfl
        intro y hy
        have hyp : y ∈ P := by
          simp only [mem_sdiff] at hy
          exact by_contra fun h => hy.2 ⟨hy.1, h⟩
        simp [coordinate_apply hi hx hyp]
      _ = _ := by rw [sum_ite_eq']; simp [hx]
  rw [← sum_sdiff (sdiff_subset : S \ P ⊆ S), hpart] at hsum
  rw [test_form]
  by_cases h : x ∈ S
  · rw [ite_eq_left h] at hsum
    exact iff_of_false (fun hzero => hb x h (by rwa [hzero, add_zero] at hsum)) (not_not.mpr h)
  · rw [ite_eq_right h, zero_add] at hsum
    exact iff_of_true hsum h

end Unity.RoughGlue
end
