module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Translated products of a normalised mass function. Row zero fixes the
representative of each class modulo common translation. -/
noncomputable section
namespace Unity.HeavyRows

open scoped Classical

variable {G : Type*} [AddCommGroup G] {d : ℕ}

structure Normal (f : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  one : f 0 = 1
  le_one : ∀ x, f x ≤ 1
  summable : Summable f

def moment (f : G → ℝ) (p : ℕ) : ℝ :=
  ∑' x : G, if x = 0 then 0 else (f x) ^ p

def labels (y : Fin d → G) : Fin (d + 1) → G := Fin.cons 0 y

def R (f : G → ℝ) (y : Fin d → G) : ℝ :=
  ∑' x : G, ∏ j : Fin (d + 1), f (x - labels y j)

def exceptional (y : Fin d → G) (a : G) : Finset (Fin (d + 1)) :=
  Finset.univ.filter (fun j => labels y j ≠ a)

def Sparse (y : Fin d → G) : Prop :=
  ∀ a : G, (d + 1) / 4 < (exceptional y a).card

def sparse (f : G → ℝ) (d p : ℕ) : ℝ :=
  ∑' y : Fin d → G, if Sparse y then R f y ^ p else 0

def grid (f : G → ℝ) (d : ℕ) : ℝ := sparse f d (d + 1)

abbrev Away (G : Type*) [Zero G] := {x : G // x ≠ 0}

/-- Fixed exceptional positions, with the frequent value translated to zero. -/
def heavy (f : G → ℝ) (q p l : ℕ) : ℝ :=
  ∑' y : Fin l → Away G,
    (∑' x : G, f x ^ (q - l) * ∏ j, f (x - (y j).val)) ^ p

end Unity.HeavyRows
end
