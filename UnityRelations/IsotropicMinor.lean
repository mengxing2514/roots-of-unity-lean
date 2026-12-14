module

public import UnityRelations.IsotropicMinorExtract
public import UnityRelations.IsotropicMinorUnscale
public import UnityRelations.ConjugateRowsLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A nonzero derivative minor from the sampled rows

The full constant block and the prescribed columns of both other blocks
are kept. The resulting minor differs from the derivative determinant by
row scalars and the initial powers attached to the derivative columns.
-/

@[expose] public section
noncomputable section

namespace Unity.IsotropicMinor
open Unity.IsotropicRows Unity.FieldAxes Unity.ConjugateRows Unity.ProgressionVariance
open Finset

variable {m r u : ℕ} [NeZero m]

omit [NeZero m] in
private theorem raw_derivative (v : ZMod m → Fin r → ℂ) (A B C : ZMod m) (j k : ℕ)
    (w : Fin 2) (l : Fin r) :
    raw v A B C (j,k) (w.succ, l) =
      (if w = 0 then (j : ℂ) else (k : ℂ)) * v (point A B C j k) l := by
  fin_cases w <;> rfl

theorem regular (xBase : Fin r → F m) (e : Fin u ↪ Fin r) (z : Fin u → ℂ)
    (he : ∀ i, (xBase (e i) : ℂ) = z i) (hz : ∀ i, z i ^ m = 1)
    (c : (ZMod m)ˣ → ℂ) (A B C : ZMod m) (j k : DividedRows.A r u → ℕ)
    (hu : ∀ a, IsUnit (point A B C (j a) (k a)))
    (hd : (Matrix.of fun a b => raw (pad (rows c (matrix xBase))) A B C
      (j a, k a) (columns e b)).det ≠ 0) :
    (DividedRows.derivativeMatrix (fun (_ : Unit) i => z i ^ B.val)
      (fun (_ : Unit) i => z i ^ C.val) () j k (sample xBase A B C j k hu)).det ≠ 0 := by
  let X := sample xBase A B C j k hu
  let D := DividedRows.derivativeMatrix (fun (_ : Unit) i => z i ^ B.val)
    (fun (_ : Unit) i => z i ^ C.val) () j k X
  let w : DividedRows.A r u → ℂ := Sum.elim (fun _ => 1) (fun i => z i.2 ^ A.val)
  let d := fun a => c (hu a).unit
  let v := pad (rows c (matrix xBase))
  have hv (a) (l) : v (point A B C (j a) (k a)) l = d a * X a l := by
    simp only [v, pad, hu a, ↓reduceDIte]
    rfl
  have hfactor : (Matrix.of fun a b => raw v A B C (j a, k a) (columns e b)) =
      Matrix.of (fun a b => d a * (w b * D a b)) := by
    ext a b
    cases b with
    | inl l =>
      change v (point A B C (j a) (k a)) l = d a * (1 * X a l)
      rw [one_mul, hv]
    | inr i =>
      change raw v A B C (j a, k a) (i.1.succ, e i.2) =
        d a * (z i.2 ^ A.val * ((if i.1 = 0 then (j a : ℂ) else (k a : ℂ)) *
          (z i.2 ^ B.val) ^ j a * (z i.2 ^ C.val) ^ k a))
      rw [raw_derivative, hv, show X a (e i.2) = _ from sample_col A B C j k hu e he hz a i.2]
      ring
  change (Matrix.of fun a b => raw v A B C (j a, k a) (columns e b)).det ≠ 0 at hd
  have hmul : (Matrix.of (fun a b => d a * (w b * D a b))).det =
      (∏ a, d a) * ((∏ b, w b) * D.det) :=
    (Matrix.det_mul_column d (Matrix.of fun a b => w b * D a b)).trans
      (congrArg (fun t => (∏ a, d a) * t) (Matrix.det_mul_row w D))
  rw [hfactor, hmul] at hd
  intro hzero
  exact hd (by rw [show D.det = 0 from hzero, mul_zero, mul_zero])

/-- Extract the rows for the local interpolation argument. The independence
hypothesis already accounts for both transformations, so no separate
condition on the scales or the right transformation is needed. -/
theorem select (xBase : Fin r → F m) (e : Fin u ↪ Fin r) (z : Fin u → ℂ)
    (he : ∀ i, (xBase (e i) : ℂ) = z i) (hz : ∀ i, z i ^ m = 1)
    (c : (ZMod m)ˣ → ℂ) (U : Matrix (Fin r) (Fin r) ℂ) (A B C : ZMod m)
    (s : Finset (ℕ × ℕ)) (hs : s.card = 3 * r)
    (hli : LinearIndepOn ℂ
      (raw (pad (Matrix.of fun n i => c n * (matrix xBase * U) n i)) A B C) ↑s) :
    ∃ f : DividedRows.A r u ↪ (ℕ × ℕ), (∀ a, f a ∈ s) ∧
      ∃ hu : ∀ a, IsUnit (point A B C (f a).1 (f a).2),
        (DividedRows.derivativeMatrix (fun (_ : Unit) i => z i ^ B.val)
          (fun (_ : Unit) i => z i ^ C.val) () (fun a => (f a).1) (fun a => (f a).2)
          (sample xBase A B C (fun a => (f a).1) (fun a => (f a).2) hu)).det ≠ 0 := by
  let y := fun a : ↥s => raw (pad (rows c (matrix xBase))) A B C a.val
  have hi : LinearIndependent ℂ y := unscale (matrix xBase) c U A B C s hli
  have hcard : Fintype.card ↥s = Fintype.card (Fin 3 × Fin r) := by simp [hs]
  obtain ⟨g, hd⟩ := extract y hi hcard (columns e)
  let f : DividedRows.A r u ↪ (ℕ × ℕ) :=
    ⟨fun a => (g a).val, Subtype.val_injective.comp g.injective⟩
  have hf (a) : f a ∈ s := (g a).property
  have hu (a) : IsUnit (point A B C (f a).1 (f a).2) := unit_of_independent hli (hf a)
  exact ⟨f, hf, hu, regular xBase e z he hz c A B C (fun a => (f a).1) (fun a => (f a).2) hu hd⟩

end Unity.IsotropicMinor
end
