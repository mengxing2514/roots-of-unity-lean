module

public import UnityRelations.MergedAxesDefs
public import UnityRelations.RectangleEntropy

@[expose] public section

/-!
# Local inputs for the uniform moment induction

For a list B, M.E B p is the p-th power sum away from zero. The
auxiliary function peakValue bounds the values of the normalized
weight away from zero. A frequent class is counted after fixing
its exceptional positions. The other classes use the entropy bound
for the q-th power, including the possibility of an empty class.
-/

namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.MergedAxes Unity.RectangleEntropy
noncomputable section

def fraction (θ : ℝ) : ℝ := 1/2 + θ/128

def eta (A : ℝ) (B : List ℕ) : ℝ := (B.map fun b : ℕ => Real.exp (-A * b / 20)).sum

def budget (A : ℝ) (B : List ℕ) (e : ℝ) (p : ℕ) : ℝ :=
  (B.prod : ℝ)^3 * Real.exp (-(A-e) * p)

def target (A : ℝ) (B : List ℕ) (p : ℕ) : ℝ := budget A B (eta A B) p

def fast (A : ℝ) (p : ℕ) : ℝ := Real.exp (-(99/100) * A * p)

def inserted (A : ℝ) (q : ℕ) : ℝ := Real.exp (-(45/100) * A * q)

/-- A fixed set of l exceptional positions contributes heavy l.
The remaining p-th power sum is sparse, its q-th power analogue is grid. -/
structure Split (M : Moments) (peakValue : List ℕ → ℝ) (θ : ℝ)
    (B : List ℕ) (q p : ℕ) (heavy : ℕ → ℝ) (sparse grid : ℝ) : Prop where
  cover : M.E (q :: B) p ≤
    (∑ l ∈ Finset.Icc 1 (q/4), (q.choose l : ℝ) * heavy l) + sparse
  heavy_nonneg : ∀ l : ℕ, 1 ≤ l → 4*l ≤ q → 0 ≤ heavy l
  minkowski : ∀ l : ℕ, 1 ≤ l → 4*l ≤ q →
    heavy l ^ (1/(p : ℝ)) ≤ M.E B p ^ ((l : ℝ)/p) +
      M.E B (q-l) * (1 + M.E B p) ^ ((l : ℝ)/p)
  sparse_nonneg : 0 ≤ sparse
  grid_nonneg : 0 ≤ grid
  norm : sparse ^ (1/(p : ℝ)) ≤ grid ^ (1/(q : ℝ))
  entropy : 0 < grid → ∃ s : ℝ,
    (∀ L : ℝ, 0 ≤ L → peakValue B ≤ Real.exp (-L) → L/4 ≤ s) ∧
    Real.log grid ≤ 2 * (q : ℝ) * Real.log (1 + M.E B (momentOrder q θ)) -
      θ/5 * (q : ℝ)^2 * s

/-- Local estimates before the inductive choice of A or the threshold
q₀. The entropy estimate need only hold above the threshold qStar. -/
structure LocalEstimates (M : Moments) (peakValue : List ℕ → ℝ)
    (θ t : ℝ) (qStar : ℕ) : Prop where
  mass : ∀ B, Allowed (fraction θ) B → ∀ p : ℕ, 1 ≤ p →
    M.E B p ≤ (Real.exp (4*t*(B.prod : ℝ)) - 1)^p
  mono : ∀ B, Allowed (fraction θ) B → ∀ r s : ℕ, 1 ≤ r → r ≤ s → M.E B s ≤ M.E B r
  empty : peakValue [] ≤ M.E [] 1
  holder : ∀ B d, Allowed (fraction θ) (d :: B) → peak B ≤ d →
    peakValue (d :: B) ≤ 2 * M.E B d ^ (1/(d : ℝ)) *
      (1 + M.E B d) ^ (((d : ℝ)-1)/d)
  reorder : ∀ {B C}, B.Perm C → peakValue B = peakValue C
  split : ∀ B q p, Allowed (fraction θ) (p :: q :: B) → peak B ≤ q → q ≤ p →
    qStar ≤ q → ∃ heavy sparse grid, Split M peakValue θ B q p heavy sparse grid

end
end Unity.MomentInduction
