module

public import UnityRelations.LeafEnergyDefs

/-! Reindexing two independent lists as one longer list. -/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical

variable {α β V : Type*} [Fintype α] [Fintype β]

theorem pairs_equiv (x : α → V) (y : β → V) (e : α ≃ β) (h : ∀ i, x i = y (e i)) :
    pairs x = pairs y := by
  simp only [pairs, card_filter]
  apply Fintype.sum_equiv (e.prodCongr e)
  intro p
  simp [h]

theorem pairs_le (x : α → V) : (pairs x : ℝ) ≤ (Fintype.card α : ℝ)^2 := by
  have h := card_filter_le (univ : Finset (α × α)) (fun p => x p.1 = x p.2)
  simpa only [pairs, card_univ, Fintype.card_prod, sq, Nat.cast_mul] using
    (Nat.cast_le (α := ℝ)).mpr h

variable [AddCommMonoid V] (x : α → V)

omit [Fintype α] in
theorem draw_append {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    draw x (m+n) (Fin.append u v) = draw x m u + draw x n v := by
  simp [draw, Fin.sum_univ_add]

theorem pairs_double (q : ℕ) :
    pairs (fun p : (Fin q → α) × (Fin q → α) => draw x q p.1 + draw x q p.2) =
      pairs (draw x (q+q)) := by
  apply pairs_equiv _ _ (Fin.appendEquiv q q)
  intro p
  exact (draw_append x p.1 p.2).symm

theorem sample_card (q : ℕ) :
    (Fintype.card (Fin q → α) : ℝ) = (Fintype.card α : ℝ)^q := by
  simp

theorem collision_eq (q : ℕ) : collision x q =
    (pairs (draw x q) : ℝ) / (Fintype.card (Fin q → α) : ℝ)^2 := by
  rw [collision, sample_card, mul_comm 2, pow_mul]

end Unity.LeafEnergy
end
