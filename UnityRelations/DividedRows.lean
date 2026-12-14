module

public import UnityRelations.DividedRowsKernel
public import UnityRelations.DividedRowsCount

/-!
# Interpolation from two divided differences per coordinate

At each point we may choose its own exponents, number of constant
columns, and constant matrix. Only the degree budget is common.
-/

@[expose] public section

namespace Unity.DividedRows

variable {α : Type*} {r u D : ℕ} {F : Finset α} {Y Z : α → Fin u → ℂ}
    {x : α} {j k : A r u → ℕ} {B : Matrix (A r u) (Fin r) ℂ}

theorem separator (hinj : Set.InjOn (fun t => (Y t, Z t)) F)
    (hx : x ∈ F) (h : Local F Y Z D x j k B) : Separator F Y Z D x := by
  refine ⟨(divided Y Z x j k B).det, ?_, eval_divided_ne Y Z x j k B h.regular, ?_⟩
  · exact (det_degree _ (fun a => j a + k a) (divided_degree Y Z x j k B)).trans h.degree
  · exact fun _ hy hyx => eval_divided_eq_zero hinj hx h hy hyx

theorem card_le (hinj : Set.InjOn (fun x => (Y x, Z x)) F)
    (h : ∀ x ∈ F, ∃ (r : ℕ) (j k : A r u → ℕ) (X : Matrix (A r u) (Fin r) ℂ),
      Local F Y Z D x j k X) :
    F.card ≤ (D + 2*u).choose (2*u) := by
  apply card_le_of_separator (Y := Y) (Z := Z)
  intro x hx
  obtain ⟨r, j, k, X, hlocal⟩ := h x hx
  exact separator hinj hx hlocal

end Unity.DividedRows
