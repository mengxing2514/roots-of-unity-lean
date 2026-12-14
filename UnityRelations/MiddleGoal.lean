module

public import UnityRelations.LeafBookBatch
public import UnityRelations.LeafBookForm
public import UnityRelations.MiddleRoutesDefs
public import UnityRelations.LeafHeavyDefs

/-!
# The two induction statements for the coefficient cutoff

A node knows an upper multiset of available middle coordinates in each
high row. Some slots may be vacant. Only actual occurrences contribute
to the main term. A leaf knows the exact positive size of every row.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleGoal
open Unity.LeafBook Unity.MiddleScan Unity.MiddleRoutes Finset
open scoped Classical

def width {τ : Type} [Fintype τ] (L : τ → Row) := ∑ i, (L i).card

def Leaf (A K : ℝ) (r H n d : ℕ) : Prop :=
  ∀ {α τ : Type} [Fintype τ] (U : Batch α H) (g : τ → ℂ),
    Function.Injective g → (∀ i, (g i)^n = 1) →
    ∀ (L : α → τ → Row) (w : τ → ℕ) (m : ℕ), 0 < m → Fintype.card τ ≤ m →
      (∀ x ∈ U.s, LeafHeavy.Valid d H m (L x)) →
      (∀ x ∈ U.s, ∀ i, (L x i).card = w i) →
      (∀ x ∈ U.s, ∀ i, NoZero (L x i)) →
      ∀ (b : U.book.I → ℂ) (β : ℂ),
        (∀ x ∈ U.s, form U.book b x + (∑ i, g i * value (L x i)) = β) →
        ∃ V : Batch α H, U.Next V ∧ (∀ i, KnownRow V.s V.book (fun x => L x i)) ∧
          V.book.size ≤ U.book.size + m ∧ U.score A r ≤ V.score A r + K * m

def Node (A K D : ℝ) (r H n m d : ℕ) : Prop :=
  ∀ {α τ : Type} [Fintype τ] (U : Batch α H) (g : τ → ℂ),
    Function.Injective g → (∀ i, (g i)^n = 1) →
    ∀ E : τ → Multiset ℂ, (∀ i, ∀ z ∈ E i, z^m = 1) →
    ∀ L : α → τ → Row, (∀ x ∈ U.s, ∀ i, projected m d (L x i) ≤ E i) →
      (∀ x ∈ U.s, ∀ i, ∀ z ∈ L x i,
        z.1 ^ (m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H) →
      (∀ x ∈ U.s, ∀ i, NoZero (L x i)) →
      ∀ (b : U.book.I → ℂ) (β : ℂ),
        (∀ x ∈ U.s, form U.book b x + (∑ i, g i * value (L x i)) = β) →
        ∃ V : Batch α H, U.Next V ∧ (∀ i, KnownRow V.s V.book (fun x => L x i)) ∧
          ∀ x ∈ V.s, V.book.size ≤ U.book.size + width (L x) ∧
            U.score A r ≤ V.score A r + K * width (L x) + D * mass E

end Unity.MiddleGoal
