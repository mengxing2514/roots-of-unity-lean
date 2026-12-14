module

public import UnityRelations.RoughProperBase
public import UnityRelations.RoughRowCounting
public import UnityRelations.RoughMiddleData

@[expose] public section

namespace Unity.RoughProjectionTransport
open Finset CyclotomicBox BoundaryTransport RoughAxes RoughProperBase
open QL.CoordinateReduction
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000

section General
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (a : I → ℕ) (b : J → ℕ) (e : I ≃ J) (he : ∀ p, a p = b (e p))

omit [DecidableEq I] [DecidableEq J] in
include he in
theorem denom_reindex :
    CyclotomicProjected.denom a = CyclotomicProjected.denom b := by
  unfold CyclotomicProjected.denom
  rw [← Equiv.prod_comp e (fun p => ((b p+1:ℕ):ℝ))]
  exact prod_congr rfl fun p _ => by rw [he p]

omit [DecidableEq I] [DecidableEq J] in
theorem whole_reindex (x y : Digits a) :
    CyclotomicLattice.whole b (reindex a b e he x) (reindex a b e he y) =
      CyclotomicLattice.whole a x y := by
  simp only [CyclotomicLattice.whole_apply]
  rw [← Equiv.prod_comp e]
  refine prod_congr rfl fun p _ => ?_
  have hEq : (reindex a b e he x (e p) = reindex a b e he y (e p)) ↔ x p = y p := by
    simp only [Fin.ext_iff,reindex_val]
  simp only [hEq,he]

/-- Pointwise form of the normalized tensor projection under a relabeling
of the prime axes. No transport of a lattice is needed for the row read. -/
theorem projection_reindex (c : Digits b → ℤ) (x : Digits a) :
    CyclotomicProjected.projection a (intCoord (c ∘ reindex a b e he)) x =
      CyclotomicProjected.projection b (intCoord c) (reindex a b e he x) := by
  simp only [CyclotomicProjected.projection_coordinate,Matrix.mulVec,dotProduct,
    denom_reindex a b e he]
  congr 1
  rw [← Equiv.sum_comp (reindex a b e he)]
  exact sum_congr rfl fun y _ => by rw [whole_reindex]; rfl

end General

section Actual
variable (R : Finset ℕ) (D A Q : ℝ)

def lowAxisEquiv : (P (small R D A Q) ⊕ P (middle R D A Q)) ≃ P (low R A Q) :=
  (partition (low R A Q) (fun p => (p:ℝ) ≤ D)).symm

theorem lowAxes_eq (p) :
    Sum.elim (Small R D A Q) (Mid R D A Q) p = n (low R A Q) (lowAxisEquiv R D A Q p) := by
  cases p <;> rfl

def lowDigits : Digits (Sum.elim (Small R D A Q) (Mid R D A Q)) ≃ Digits (n (low R A Q)) :=
  reindex _ _ (lowAxisEquiv R D A Q) (lowAxes_eq R D A Q)

abbrev ReadGrid := RoughRowCounting.Grid (n (high R A Q)) (n (low R A Q)) (n (reference R A Q))

def lowGrid : ReadGrid R A Q ≃ Digits (n R) :=
  (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) ((lowDigits R D A Q).symm.trans
      (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q)).symm))).trans
    (tupleDigits R D A Q)

theorem lowGrid_apply (w : Row R A Q) (x : MidDigits R D A Q) (a : SmallDigits R D A Q) :
    lowGrid R D A Q (w.1,(w.2,lowDigits R D A Q
      (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q) (a,x)))) =
      grid R D A Q ((w,x),a) := by
  change tupleDigits R D A Q (w.1,(w.2,
    (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q)).symm
      ((lowDigits R D A Q).symm (lowDigits R D A Q
        (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q) (a,x)))))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,grid_apply]

theorem read_row (c : Digits (n R) → ℤ) (w : Row R A Q)
    (u : Digits (n (low R A Q))) :
    RoughRowCounting.read (n (high R A Q)) (n (low R A Q)) (n (reference R A Q))
      (c ∘ lowGrid R D A Q) (w.1,(w.2,u)) =
    CyclotomicProjected.projection (n (low R A Q))
      (intCoord (fun z => c (lowGrid R D A Q (w.1,(w.2,z))))) u := rfl

theorem row_projection (c : Digits (n R) → ℤ) (w : Row R A Q)
    (u : Digits (Sum.elim (Small R D A Q) (Mid R D A Q))) :
    CyclotomicProjected.projection (Sum.elim (Small R D A Q) (Mid R D A Q))
      (intCoord (CyclotomicProduct.split (Small R D A Q) (Mid R D A Q)
        (fun a x => c (grid R D A Q ((w,x),a))))) u =
    RoughRowCounting.read (n (high R A Q)) (n (low R A Q)) (n (reference R A Q))
      (c ∘ lowGrid R D A Q) (w.1,(w.2,lowDigits R D A Q u)) := by
  have he : CyclotomicProduct.split (Small R D A Q) (Mid R D A Q)
      (fun a x => c (grid R D A Q ((w,x),a))) =
    (fun z => c (lowGrid R D A Q (w.1,(w.2,z)))) ∘ lowDigits R D A Q := by
    funext u
    obtain ⟨⟨a,x⟩,rfl⟩ := (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q)).surjective u
    change c (grid R D A Q ((w,x),a)) = c (lowGrid R D A Q (w.1,(w.2,_)))
    rw [lowGrid_apply]
  rw [he,read_row]
  exact projection_reindex _ _ _ (lowAxes_eq R D A Q) _ _

theorem read_eq_rowCorr (c d : Digits (n R) → ℤ)
    (hs : ∀ p, 0 < Small R D A Q p) (hm : ∀ p, 0 < Mid R D A Q p)
    (h : RoughRowCounting.read (n (high R A Q)) (n (low R A Q)) (n (reference R A Q))
      (c ∘ lowGrid R D A Q) =
      RoughRowCounting.read (n (high R A Q)) (n (low R A Q)) (n (reference R A Q))
      (d ∘ lowGrid R D A Q)) :
    ∀ w x, RoughMiddleData.rowCorr (Small R D A Q) (Mid R D A Q) (c ∘ grid R D A Q) (w,x) =
      RoughMiddleData.rowCorr (Small R D A Q) (Mid R D A Q) (d ∘ grid R D A Q) (w,x) := by
  intro w x
  apply congrFun (RoughCorrelations.projected_eq_corr _ _ hs hm _ _ ?_) x
  apply WithLp.ofLp_injective 2
  funext u
  change CyclotomicProjected.projection (Sum.elim (Small R D A Q) (Mid R D A Q))
      (intCoord (CyclotomicProduct.split (Small R D A Q) (Mid R D A Q)
        (fun a x => c (grid R D A Q ((w,x),a))))) u =
    CyclotomicProjected.projection (Sum.elim (Small R D A Q) (Mid R D A Q))
      (intCoord (CyclotomicProduct.split (Small R D A Q) (Mid R D A Q)
        (fun a x => d (grid R D A Q ((w,x),a))))) u
  rw [row_projection,row_projection,h]

def rowGridEquiv : ReadGrid R A Q ≃ Grid (Row R A Q) (Small R D A Q) (Mid R D A Q) :=
  (lowGrid R D A Q).trans (grid R D A Q).symm

theorem rowGridEquiv_apply (w : Row R A Q) (x : MidDigits R D A Q) (a : SmallDigits R D A Q) :
    rowGridEquiv R D A Q (w.1,(w.2,lowDigits R D A Q
      (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q) (a,x)))) = ((w,x),a) := by
  change (grid R D A Q).symm (lowGrid R D A Q (w.1,(w.2,_))) = _
  rw [lowGrid_apply,Equiv.symm_apply_apply]

theorem grid_rowGridEquiv (z : ReadGrid R A Q) :
    grid R D A Q (rowGridEquiv R D A Q z) = lowGrid R D A Q z := by
  exact (grid R D A Q).apply_symm_apply _

theorem lowGrid_value (z : ReadGrid R A Q) :
    PrimeCycle.value (n R) (lowGrid R D A Q z) =
    PrimeCycle.value (n (reference R A Q)) z.1 *
      (PrimeCycle.value (n (high R A Q)) z.2.1 * PrimeCycle.value (n (low R A Q)) z.2.2) := by
  rcases z with ⟨r,h,lo⟩
  obtain ⟨u,rfl⟩ := (lowDigits R D A Q).surjective lo
  obtain ⟨⟨a,x⟩,rfl⟩ := (CyclotomicProduct.joined (Small R D A Q) (Mid R D A Q)).surjective u
  rw [lowGrid_apply R D A Q (r,h) x a,value_grid,lowDigits,value_reindex]
  change _ = _ * (_ * PrimeCycle.value _ (CyclotomicProduct.join _ _ (a,x)))
  rw [CyclotomicProduct.value_join,mul_assoc]

theorem lowGrid_total (c : Digits (n R) → ℤ) :
    PrimeCycle.total (n R) c =
      ∑ z : ReadGrid R A Q, (c (lowGrid R D A Q z) : ℂ) *
        (PrimeCycle.value (n (reference R A Q)) z.1 *
          (PrimeCycle.value (n (high R A Q)) z.2.1 * PrimeCycle.value (n (low R A Q)) z.2.2)) := by
  unfold PrimeCycle.total
  rw [← Equiv.sum_comp (lowGrid R D A Q)]
  exact sum_congr rfl fun z _ => by rw [lowGrid_value]


end Actual
end
end Unity.RoughProjectionTransport
