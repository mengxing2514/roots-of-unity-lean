module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-! Coordinates, constant columns and the two derivative columns at a
chosen interpolation point. The number of constant columns may vary. -/
noncomputable section
namespace Unity.DividedRows

abbrev Var (u : ℕ) := Fin 2 × Fin u
abbrev A (r u : ℕ) := Fin r ⊕ Var u

variable {α : Type*} {r u : ℕ}

def point (Y Z : α → Fin u → ℂ) (x : α) (i : Var u) : ℂ :=
  if i.1 = 0 then Y x i.2 else Z x i.2

def InSpan (X : Matrix (A r u) (Fin r) ℂ) (v : A r u → ℂ) : Prop :=
  ∃ b : Fin r → ℂ, ∀ a, ∑ l, X a l * b l = v a

def derivativeMatrix (Y Z : α → Fin u → ℂ) (x : α)
    (j k : A r u → ℕ) (X : Matrix (A r u) (Fin r) ℂ) : Matrix (A r u) (A r u) ℂ :=
  Matrix.of fun a => Sum.elim (X a) fun i =>
    (if i.1 = 0 then (j a : ℂ) else (k a : ℂ)) *
      Y x i.2 ^ j a * Z x i.2 ^ k a

structure Local (F : Finset α) (Y Z : α → Fin u → ℂ) (D : ℕ) (x : α)
    (j k : A r u → ℕ) (X : Matrix (A r u) (Fin r) ℂ) : Prop where
  degree : ∑ a, (j a + k a) ≤ D
  base : ∀ i : Fin u, InSpan X (fun a => Y x i ^ j a * Z x i ^ k a)
  relation : ∀ y ∈ F, ∃ c : Fin u → ℂ, (∀ i, c i ≠ 0) ∧
    InSpan X (fun a => ∑ i, c i * Y y i ^ j a * Z y i ^ k a)
  regular : (derivativeMatrix Y Z x j k X).det ≠ 0

def Separator (F : Finset α) (Y Z : α → Fin u → ℂ) (D : ℕ) (x : α) : Prop :=
  ∃ p : MvPolynomial (Var u) ℂ, p.totalDegree ≤ D ∧
    MvPolynomial.eval (point Y Z x) p ≠ 0 ∧
    ∀ y ∈ F, y ≠ x → MvPolynomial.eval (point Y Z y) p = 0

end Unity.DividedRows
end
