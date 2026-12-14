module

public import UnityRelations.AxisMassDefs
public import UnityRelations.MomentInsertion

@[expose] public section

/-! Models of the signed geometric distribution and their iterated axes. -/
noncomputable section
namespace Unity.Correlation

open Unity.HeavyRows

structure Model where
  ι : Type
  G : Type
  [fin : Fintype ι]
  [group : AddCommGroup G]
  [count : Countable G]
  a : ι → G
  t : ι → ℝ
  t_pos : ∀ i, 0 < t i
  t_lt_one : ∀ i, t i < 1

attribute [instance] Model.fin Model.group Model.count

namespace Model

variable (M : Model)

theorem t_nonneg (i : M.ι) : 0 ≤ M.t i := (M.t_pos i).le

def f : M.G → ℝ := Correlation.f M.a M.t

def step (d : ℕ) : Model where
  ι := Fin (d + 1) × M.ι
  G := Fin d → M.G
  a := axis M.a d
  t := axisT M.t d
  t_pos ij := M.t_pos ij.2
  t_lt_one ij := M.t_lt_one ij.2

def run : List ℕ → Model
  | [] => M
  | p :: B => (run B).step (p - 1)

/-- A zero length has one empty product and no nonzero points. -/
def zeroMass (B : List ℕ) : ℝ :=
  if 0 ∈ B then 1 else F (M.run B).a (M.run B).t 0

def energy (B : List ℕ) (p : ℕ) : ℝ :=
  if 0 ∈ B ∨ p = 0 then 0 else moment (M.run B).f p

def peakValue (B : List ℕ) : ℝ :=
  sSup (insert 0 (Set.range (fun x : {x : (M.run B).G // x ≠ 0} => (M.run B).f x.val)))

end Model
end Unity.Correlation
end
