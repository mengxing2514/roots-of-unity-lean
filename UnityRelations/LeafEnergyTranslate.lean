module

public import UnityRelations.LeafEnergyDraw
import Mathlib.Tactic.Abel

/-!
# Passing from a sum to one summand

Fix all but the first coordinate by averaging over the remaining
coordinates. The direction space stays fixed.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEnergy
open Finset
open scoped Classical

variable {α V : Type*} [Fintype α] [AddCommGroup V] [Module ℚ V]

theorem count_draw (x : α → V) (m : ℕ) (c : V) (W : Submodule ℚ V) :
    (univ.filter (fun u : Fin (m+1) → α => draw x (m+1) u - c ∈ W)).card =
      ∑ v : Fin m → α, (univ.filter (fun i => x i - (c - draw x m v) ∈ W)).card := by
  let e : α × (Fin m → α) ≃ (Fin (m+1) → α) := Fin.consEquiv (fun _ => α)
  rw [card_filter]
  simp_rw [card_filter]
  rw [sum_comm]
  symm
  let g : α × (Fin m → α) → ℕ := fun p =>
    if x p.1 - (c - draw x m p.2) ∈ W then 1 else 0
  change ∑ i, ∑ v, g (i, v) = _
  rw [← Fintype.sum_prod_type g]
  apply Fintype.sum_equiv e
  intro p
  have he : draw x (m+1) (e p) - c = x p.1 - (c - draw x m p.2) := by
    change draw x (m+1) (Fin.cons p.1 p.2) - c = _
    simp only [draw, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel
  rw [he]

theorem translate [Nonempty α] (x : α → V) {q : ℕ} (hq : 0 < q)
    (c : V) (W : Submodule ℚ V) {d : ℝ}
    (h : (Fintype.card (Fin q → α) : ℝ) ≤
      d * ((univ.filter (fun u => draw x q u - c ∈ W)).card : ℝ)) :
    ∃ c' : V, (Fintype.card α : ℝ) ≤
      d * ((univ.filter (fun i => x i - c' ∈ W)).card : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [count_draw, Nat.cast_sum, mul_sum] at h
  have hh : (Fintype.card (Fin (m+1) → α) : ℝ) =
      ∑ _v : Fin m → α, (Fintype.card α : ℝ) := by
    rw [sum_const, nsmul_eq_mul, card_univ, sample_card, sample_card, pow_succ]
  rw [hh] at h
  obtain ⟨v, _, hv⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨c - draw x m v, hv⟩

end Unity.LeafEnergy
end
