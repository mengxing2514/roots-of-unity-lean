module

public import UnityRelations.LeafTuplesCollision
public import UnityRelations.LeafTuplesCost
public import UnityRelations.LeafTuplesRows
public import UnityRelations.LeafEnergy
import Mathlib.Tactic.Positivity

/-!
# Counting row multisets from collisions of the residual target

Transfer a collision estimate to the full row vectors and apply the
rational concentration theorem. On the resulting affine space, count
the multisets with the simultaneous row estimate.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafTuples
open Unity.MiddleScan Finset Real
open scoped Classical

theorem card_bound {α : Type*} [Fintype α] [Nonempty α] {ι : Type} [Fintype ι]
    {n d H m r : ℕ} {B C ρ D : ℝ}
    (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hG : LeafGeometry.Bound C (2 ^ r)) (hC : 0 ≤ C)
    (hR : RowSpace.Bound B d ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, (2 ^ r) ^ 20 < p)
    (hdp : ∀ p ∈ d.primeFactors, p ≤ 2 ^ r)
    (hH : H ≤ 2 ^ r) (hι : Fintype.card ι ≤ m)
    (g : ι → ℂ) (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (L : α → ι → Row) (hL : ∀ x, LeafHeavy.Valid d H m (L x))
    (w : ι → ℕ) (hw : ∀ x i, (L x i).card = w i)
    (hz : ∀ x i, NoZero (L x i)) (hinj : Function.Injective (Rts L))
    (S : Finset (LeafHeavy.Entry ι)) (hs : ∀ x, LeafHeavy.R (2 ^ r) (L x) = S)
    (β : ℂ) (hcol : exp (-D) ≤ LeafEnergy.collision (target L g β) (2 ^ r)) :
    log (Fintype.card α : ℝ) ≤ m * log ρ + K B C * (m + D / r + 1) := by
  have hv := collision_transfer hG hC hn hd hc hnp hdp hH le_rfl hι g hi hg L hL S hs β hcol
  obtain ⟨c, W, hW, hdim, hmass⟩ :=
    LeafEnergy.concentration (rowSums L) hr (by positivity : 0 ≤ D + 2 * C * m) hv
  have ha := affine_bound hR hB hρ L hL w hw hz hinj c W
  exact log_bound hr hD hC hB hρ Fintype.card_pos hdim (hmass.trans ha)

end Unity.LeafTuples
end
