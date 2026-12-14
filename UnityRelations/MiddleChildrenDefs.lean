module

public import UnityRelations.MiddleGoal
public import UnityRelations.MiddleRoutesWeights

/-!
# The interface for processing all children of one middle prime

The old readout in child j contains a correction from earlier B rows.
The total cost is evaluated on each sample still present at the end.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleChildren
open Unity.LeafBook Unity.MiddleScan Unity.MiddleRoutes Unity.MiddleGoal Finset
open scoped Classical

variable {α τ : Type} [Fintype τ] {p : ℕ} [NeZero p]

def Y (A₁ B₁ : α → τ → Fin p → Row) (j : Fin p) (w : α) (t : τ) : Row :=
  child (A₁ w t j) (B₁ w t j)

def flags (A₁ B₁ : α → τ → Fin p → Row) (j : Fin p) (w : α) : ℝ :=
  2 * (decay j * (∑ t, ((A₁ w t j).card : ℝ)) +
    (j.val : ℝ) * (∑ t, ((B₁ w t j).card : ℝ)))

def charge (K D : ℝ) (E : Fin p → τ → Multiset ℂ)
    (A₁ B₁ : α → τ → Fin p → Row) (j : Fin p) (w : α) : ℝ :=
  K * width (Y A₁ B₁ j w) + D * mass (E j) + flags A₁ B₁ j w

def Run (A K D : ℝ) (r H n m d : ℕ) : Prop :=
  ∀ {α τ : Type} [Fintype τ] {p : ℕ} [NeZero p] (U : Batch α H) (g : τ → ℂ),
    Function.Injective g → (∀ i, (g i)^n = 1) →
    ∀ E : Fin p → τ → Multiset ℂ, (∀ j t, ∀ z ∈ E j t, z^m = 1) →
    ∀ (A₁ B₁ : α → τ → Fin p → Row) (e : α → τ → Fin p → Fin p),
      (∀ w ∈ U.s, ∀ t, A₁ w t 0 = 0) →
      (∀ w ∈ U.s, ∀ t, B₁ w t 0 = 0) →
      (∀ j : Fin p, 0 < j → ∀ w ∈ U.s, ∀ t, e w t j < j) →
      (∀ j, ∀ w ∈ U.s, ∀ t, projected m d (Y A₁ B₁ j w t) ≤ E j t) →
      (∀ j, ∀ w ∈ U.s, ∀ t, ∀ z ∈ Y A₁ B₁ j w t,
        z.1 ^ (m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H) →
      (∀ j, ∀ w ∈ U.s, ∀ t, NoZero (Y A₁ B₁ j w t)) →
      ∀ (b : Fin p → U.book.I → ℂ) (β : Fin p → ℂ),
        (∀ j, ∀ w ∈ U.s, form U.book (b j) w -
          (∑ i ∈ univ.filter (· < j), ∑ t, g t * value (B₁ w t i)) +
          (∑ t, g t * value (Y A₁ B₁ j w t)) = β j) →
        ∃ V : Batch α H, U.Next V ∧
          (∀ t j, KnownRow V.s V.book (fun w => A₁ w t j)) ∧
          (∀ t j, KnownRow V.s V.book (fun w => B₁ w t j)) ∧
          (∃ e₀ : τ → Fin p → Fin p,
            ∀ w ∈ V.s, ∀ t j, B₁ w t j ≠ 0 → e w t j = e₀ t j) ∧
          ∀ w ∈ V.s, V.book.size ≤ U.book.size + ∑ j, width (Y A₁ B₁ j w) ∧
            U.score A r ≤ V.score A r + ∑ j, charge K D E A₁ B₁ j w

end Unity.MiddleChildren
end
