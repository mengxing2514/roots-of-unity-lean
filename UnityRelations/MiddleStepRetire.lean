module

public import UnityRelations.MiddleReturn
public import UnityRelations.LeafBookStep
public import UnityRelations.MiddleBranchDefs

/-! Complete a middle node once all the child flags have been recovered. -/

@[expose] public section
noncomputable section
namespace Unity.MiddleStep
open Finset Unity.MiddleScan Unity.MiddleAxis Unity.LeafBook
open scoped Classical

/-- Fix the retired roots, register their individual coefficients and
restore the complete parent. The new variables are counted exactly. -/
theorem retire {α τ : Type} [Fintype τ] {p m d H r : ℕ} [NeZero p]
    {u : Fin p → ℂ} {A B ρ : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A)
    (hp : p.Prime) (hc : p.Coprime (m*d)) (hu : ∀ i, u i ^ p = 1)
    (hi : Function.Injective u) (hB : 1 ≤ B) (hρ : 1 ≤ ρ)
    (hb : RowSpace.Bound B ((p*m)*d) ρ) (V : Batch α H) (L : α → τ → Row)
    (S : ∀ w t, Scan u (rows m d u (L w t))) (e₀ : τ → Fin p → Fin p)
    (hX : ∀ t j, KnownRow V.s V.book (fun w => (S w t).A j))
    (hY : ∀ t j, KnownRow V.s V.book (fun w => (S w t).B j))
    (he : ∀ w ∈ V.s, ∀ t j, (S w t).B j ≠ 0 → (S w t).e j = e₀ t j)
    (hL : ∀ w ∈ V.s, ∀ t, ∀ z ∈ L w t,
      z.1 ^ ((p*m)*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H) :
    ∃ W : Batch α H, V.Next W ∧ (∀ t, KnownRow W.s W.book (fun w => L w t)) ∧
      ∀ w ∈ W.s, W.book.size = V.book.size + MiddleGoal.width (MiddleBranch.R S w) ∧
        V.score A r ≤ W.score A r + (Real.log ρ + (Real.log 2 + 2 * Real.log B) + 12*A) *
          MiddleGoal.width (MiddleBranch.R S w) := by
  have hvalid (w : α) (hw : w ∈ V.s) := MiddleBranch.valid_retired hc S w (hL w hw)
  have hrestore (w : α) (hw : w ∈ V.s) (t : τ) : restore u (rows m d u (L w t)) = L w t :=
    restore_rows hp hc hu hi (fun z hz => (hL w hw t z hz).1)
  obtain ⟨s,hs,hsn,P,hP,hprice⟩ := MiddleReturn.select V L S e₀ hY he
    (fun w hw t z hz => (hvalid w hw t z hz).1) hB hρ hb
  let U := V.cut s hs hsn
  have hVU : V.Next U := V.next_cut s hs hsn
  obtain ⟨W,hUW,_,hR,hsize⟩ := U.register_only hA hr (MiddleBranch.R S) P hP
    (fun w hw t z hz => (hvalid w (hs hw) t z hz).2.2)
  have hVW := hVU.trans hUW
  refine ⟨W,hVW,MiddleReturn.finish V L S e₀ hX hY he hrestore W hVW hR,?_⟩
  intro w hw
  obtain ⟨hn,hscore⟩ := hsize w hw
  refine ⟨hn,?_⟩
  have hcut : V.score A r - U.score A r = Real.log V.s.card - Real.log s.card :=
    V.cut_score s hs hsn
  have hcost : Real.log V.s.card ≤ Real.log s.card + (MiddleGoal.width (MiddleBranch.R S w) : ℝ) *
      (Real.log ρ + (Real.log 2 + 2 * Real.log B)) := by
    simpa only [MiddleGoal.width,MiddleBranch.R,Nat.cast_sum] using hprice w (hUW.1 hw)
  linarith only [hcost,hcut,hscore]

end Unity.MiddleStep
end
