import UniformCount.FiniteEntropyCode
import UnityRelations.CyclotomicSliceDefs
import Mathlib.Analysis.Real.Sqrt

/-!
Finite measurements for binary sums. A vanishing integral relation is
detected by the first family. The second family factors through the sum
and detects every nonzero value. All sizes are sums of Euclidean norms.
-/
noncomputable section
namespace UniformCount.Dense
open scoped Classical
open Unity.CyclotomicSlice

variable {ι : Type} [Fintype ι]

def length (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)
def evalZ (v : ι → ℂ) (x : ι → ℤ) : ℂ := ∑ i, (x i : ℂ) * v i
def readZ (b : ι → ℝ) (x : ι → ℤ) : ℝ := ∑ i, (x i : ℝ) * b i
def evalBits (v : ι → ℂ) (x : ι → Bool) : ℂ := ∑ i, if x i then v i else 0

def Separates {A : Type} (v : ι → ℂ) (b : A → ι → ℝ) : Prop :=
  ∀ x : ι → ℤ, evalZ v x = 0 → x ≠ 0 → ∃ a, 1 ≤ |readZ (b a) x|

def Detects {B : Type} (v : ι → ℂ) (c : B → ι → ℝ) : Prop :=
  (∀ x : ι → ℤ, evalZ v x = 0 → ∀ j, readZ (c j) x = 0) ∧
  (∀ x : ι → ℤ, evalZ v x ≠ 0 → ∃ j, 1 ≤ |readZ (c j) x|)

def HasSensors (v : ι → ℂ) (s t : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (b : A → ι → ℝ) (c : B → ι → ℝ),
    Separates v b ∧ Detects v c ∧ (∑ a, length (b a)) ≤ s ∧ (∑ j, length (c j)) ≤ t

def DenseAt (n Q : ℕ) : Prop :=
  ∃ S : Finset (R n), n ≤ S.card * Q ∧ IndependentSums S (fun z => z.val)

def cutoff : ℕ := 2 ^ 64

def gain (p : ℕ) : ℝ :=
  Real.exp ((Real.log (p : ℝ) - 1) / (2 * (p : ℝ)))

def debt (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (∏ q ∈ S with q < p, gain q) / ((p : ℝ) * Real.sqrt (p : ℝ))

end UniformCount.Dense
