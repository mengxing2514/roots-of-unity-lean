module

public import UnityRelations.ConjugateRows
public import UnityRelations.DividedRowsDefs
public import UnityRelations.ProgressionVarianceDefs

/-!
Two power coordinates determine the root when their exponents generate
the unit ideal. Sampling the embeddings along a translated progression
then places both the base monomials and every witnessed relation in the
span of the same constant columns.
-/

@[expose] public section
noncomputable section

namespace Unity.ConjugateRows
open Unity.FieldAxes Submodule

variable {m r u : ℕ} [NeZero m]

theorem power_point (A B C : ZMod m) (j k : ℕ) {z : ℂ} (hz : z ^ m = 1) :
    z ^ (ProgressionVariance.point A B C j k).val =
      z ^ A.val * (z ^ B.val) ^ j * (z ^ C.val) ^ k := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply pow_eq_pow_of_modEq _ hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [ProgressionVariance.point, Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
    mul_comm B, mul_comm C]

theorem recover {B C : ZMod m} (good : ProgressionVariance.Good B C)
    {x y : ℂ} (hx : x ^ m = 1) (hy : y ^ m = 1)
    (hb : x ^ B.val = y ^ B.val) (hc : x ^ C.val = y ^ C.val) : x = y := by
  obtain ⟨s, t, h⟩ := good
  have he : B.val * s.val + C.val * t.val ≡ 1 [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_one,
      mul_comm B, mul_comm C] using h
  have hr {z : ℂ} (hz : z ^ m = 1) :
      (z ^ B.val) ^ s.val * (z ^ C.val) ^ t.val = z := by
    rw [← pow_mul, ← pow_mul, ← pow_add, pow_eq_pow_of_modEq he hz, pow_one]
  exact (hr hx).symm.trans (by rw [hb, hc, hr hy])

theorem point_injOn {α : Type*} {B C : ZMod m} (S : Set α) (z : α → Fin u → ℂ)
    (hz : ∀ y ∈ S, ∀ i, z y i ^ m = 1) (hinj : Set.InjOn z S)
    (good : ProgressionVariance.Good B C) :
    Set.InjOn (DividedRows.point (fun y i => z y i ^ B.val) (fun y i => z y i ^ C.val)) S := by
  intro x hx y hy he
  apply hinj hx hy
  funext i
  apply recover good (hz x hx i) (hz y hy i)
  · simpa [DividedRows.point] using congrFun he (0, i)
  · simpa [DividedRows.point] using congrFun he (1, i)

def sample (xBase : Fin r → F m) (A B C : ZMod m) (j k : DividedRows.A r u → ℕ)
    (hu : ∀ a, IsUnit (ProgressionVariance.point A B C (j a) (k a))) :
    Matrix (DividedRows.A r u) (Fin r) ℂ :=
  Matrix.of fun a l => matrix xBase (hu a).unit l

variable {xBase : Fin r → F m} {z : Fin u → ℂ} (A B C : ZMod m)
  (j k : DividedRows.A r u → ℕ)
  (hu : ∀ a, IsUnit (ProgressionVariance.point A B C (j a) (k a)))

theorem sample_col (e : Fin u ↪ Fin r) (he : ∀ i, (xBase (e i) : ℂ) = z i)
    (hz : ∀ i, z i ^ m = 1) (a : DividedRows.A r u) (i : Fin u) :
    sample xBase A B C j k hu a (e i) =
      z i ^ A.val * (z i ^ B.val) ^ j a * (z i ^ C.val) ^ k a := by
  change (sigma (hu a).unit (xBase (e i)) : ℂ) = _
  rw [sigma_coe_root _ (by rw [he i, hz i]), he i, (hu a).unit_spec, power_point _ _ _ _ _ (hz i)]

private theorem root_ne_zero {w : ℂ} (h : w ^ m = 1) : w ≠ 0 := by
  intro hw
  rw [hw, zero_pow (NeZero.ne m)] at h
  exact zero_ne_one h

theorem local_base (e : Fin u ↪ Fin r) (he : ∀ i, (xBase (e i) : ℂ) = z i)
    (hz : ∀ i, z i ^ m = 1) (i : Fin u) :
    DividedRows.InSpan (sample xBase A B C j k hu)
      (fun a => (z i ^ B.val) ^ j a * (z i ^ C.val) ^ k a) := by
  refine ⟨Pi.single (e i) (z i ^ A.val)⁻¹, fun a => ?_⟩
  rw [Finset.sum_eq_single (e i), Pi.single_eq_same, sample_col A B C j k hu e he hz a i,
    mul_assoc (z i ^ A.val), mul_comm _ (z i ^ A.val)⁻¹, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (root_ne_zero (hz i))), one_mul]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, mul_zero]
  · simp

theorem local_relation {W : Submodule ℚ ℂ}
    (hw : ∀ w : ℂ, w ∈ W → w ∈ F m → w ∈ span ℚ (Set.range (fun i => (xBase i : ℂ))))
    (hz : ∀ i, z i ^ m = 1) (c : Fin u → ℚ) (hc : ∀ i, c i ≠ 0)
    (hmem : (∑ i, (c i : ℂ) * z i) ∈ W) :
    ∃ d : Fin u → ℂ, (∀ i, d i ≠ 0) ∧ DividedRows.InSpan (sample xBase A B C j k hu)
      (fun a => ∑ i, d i * (z i ^ B.val) ^ j a * (z i ^ C.val) ^ k a) := by
  obtain ⟨t, ht⟩ := coords_of_mem hw z hz c hmem
  refine ⟨fun i => (c i : ℂ) * z i ^ A.val,
    fun i => mul_ne_zero (Rat.cast_ne_zero.mpr (hc i))
      (pow_ne_zero _ (root_ne_zero (hz i))), fun l => (t l : ℂ), fun a => ?_⟩
  calc
    _ = ∑ l, (t l : ℂ) * matrix xBase (hu a).unit l :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [← ht (hu a).unit, (hu a).unit_spec]
      apply Finset.sum_congr rfl
      intro i _
      rw [power_point _ _ _ _ _ (hz i)]
      simp only [mul_assoc]

end Unity.ConjugateRows
