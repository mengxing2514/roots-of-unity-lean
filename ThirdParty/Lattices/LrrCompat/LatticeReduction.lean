module

public import QL.Lattice.Euclid.Dual.Duality
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! The invariant extremal saturated lattice and the finite-quotient
expression for the discriminant. The quotient is computed by ordinary
reduction modulo the common positive denominator; no choice of Smith
normal form or prime-adic lattice is needed. -/

namespace QL.CovolReduction

open Euclid Real
open scoped Pointwise

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Z M : Submodule ℤ V}

/-- A self-dual ambient integer lattice makes every sublattice integral. -/
theorem le_dual_of_integral (hZ : dual Z = Z) (hM : M ≤ Z) : M ≤ dual M := by
  intro x hx
  apply mem_dual.mpr
  refine ⟨Submodule.subset_span hx, ?_⟩
  have hxZ : x ∈ dual Z := by rw [hZ]; exact hM hx
  exact fun y hy => (mem_dual.mp hxZ).2 y (hM hy)

/-- The auxiliary linear map multiplies by the denominator and then reduces
modulo the same multiple of the full ambient lattice. -/
noncomputable def reduction (N : ℕ) (hN : ∀ x ∈ dual M, N • x ∈ Z) :
    dual M →ₗ[ℤ] Z ⧸ LinearMap.range (LinearMap.lsmul ℤ Z (N : ℤ)) :=
  let f : dual M →ₗ[ℤ] Z := {
    toFun := fun x => ⟨N • (x : V), hN _ x.property⟩
    map_add' := fun x y => by ext; simp
    map_smul' := fun r x => by
      ext
      change N • (r • (x : V)) = r • (N • (x : V))
      exact smul_comm N r (x : V) }
  (LinearMap.range (LinearMap.lsmul ℤ Z (N : ℤ))).mkQ.comp f

theorem reduction_kernel (hs : IsSaturated M Z) (N : ℕ) (hpos : 0 < N)
    (hN : ∀ x ∈ dual M, N • x ∈ Z) (x : dual M) :
    reduction N hN x = 0 ↔ (x : V) ∈ M := by
  change Submodule.Quotient.mk (⟨N • (x : V), hN _ x.property⟩ : Z) =
    (0 : Z ⧸ LinearMap.range (LinearMap.lsmul ℤ Z (N : ℤ))) ↔ (x : V) ∈ M
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    have he : N • (y : V) = N • (x : V) := by
      have hh := congrArg Subtype.val hy
      simpa [natCast_zsmul] using hh
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hx : (y : V) = (x : V) := smul_right_injective V hn (by
      simpa [Nat.cast_smul_eq_nsmul] using he)
    exact hs.mem _ (hx ▸ y.property) (mem_dual.mp x.property).1
  · intro hx
    use ⟨(x : V), hs.le hx⟩
    apply Subtype.ext
    simp [natCast_zsmul]

variable [FiniteDimensional ℝ V]

/-- The discriminant is the cardinality of the image of this reduction. -/
theorem covol_sq_eq_card_reduction (h : IsDiscreteLattice Z) (hZ : dual Z = Z)
    (hs : IsSaturated M Z) (N : ℕ) (hpos : 0 < N)
    (hN : ∀ x ∈ dual M, N • x ∈ Z) :
    covolume M ^ 2 = (Nat.card (LinearMap.range (reduction N hN)) : ℝ) := by
  let hM := h.mono hs.le
  let f := reduction N hN
  have hf : f.toAddMonoidHom.ker = M.toAddSubgroup.addSubgroupOf (dual M).toAddSubgroup := by
    ext x
    exact reduction_kernel hs N hpos hN x
  have hindex : M.toAddSubgroup.relIndex (dual M).toAddSubgroup =
      Nat.card (LinearMap.range f) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, ← hf]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f.toAddMonoidHom).toEquiv
  have e := hM.isLat_dual.covol_eq_relIndex_mul (le_dual_of_integral hZ hs.le) hM.rk_dual.symm
  rw [hindex] at e
  calc
    covolume M ^ 2 = covolume M * covolume M := sq _
    _ = (Nat.card (LinearMap.range f) : ℝ) * covolume (dual M) * covolume M :=
      congrArg (· * covolume M) e
    _ = _ := by rw [mul_assoc, hM.covol_dual, mul_one]

end QL.CovolReduction
