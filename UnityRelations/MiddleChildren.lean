module

public import UnityRelations.MiddleChildrenDefs
public import UnityRelations.MiddleChildrenFlags
public import UnityRelations.MiddleChildrenTraverse

/-!
# Updating a book along all children

Before applying the induction hypothesis, represent the contributions
of the earlier B rows as one linear readout of the current book.
After the child returns, recover every flag and restrict all previous
information to the same nonempty family.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleChildren
open Unity.LeafBook Unity.MiddleScan Unity.MiddleRoutes Unity.MiddleGoal Finset
open scoped Classical

theorem run {A K D : ℝ} {r H n m d : ℕ}
    (ih : Node A K D r H n m d) : Run A K D r H n m d := by
  intro α τ inst p hp U g hg hgp E hE X B e hx hb he hproj hpow hz b β heq
  apply traverse U A r X B e (fun j w => width (Y X B j w)) (charge K D E X B)
  intro j V huv hprevious
  have hread : Known U.s U.book (form U.book (b j)) := ⟨b j, fun _ _ => rfl⟩
  have hknown := (huv.known hread).add (correction (V := V) g B j hprevious).neg
  obtain ⟨b', hb'⟩ := hknown
  have heq' : ∀ w ∈ V.s,
      form V.book b' w + (∑ t, g t * value (Y X B j w t)) = β j := by
    intro w hw
    rw [form, hb' w hw]
    simpa only [sub_eq_add_neg] using heq j w (huv.1 hw)
  obtain ⟨W, hvw, hchild, hbudget⟩ :=
    ih V g hg hgp (E j) (hE j) (Y X B j)
      (fun w hw => hproj j w (huv.1 hw))
      (fun w hw => hpow j w (huv.1 hw))
      (fun w hw => hz j w (huv.1 hw)) b' (β j) heq'
  have huw := huv.trans hvw
  obtain ⟨T, hwt, hsize, hX, hB, he₀, hflags⟩ :=
    recover A r W j (fun w t => X w t j) (fun w t => B w t j) (fun w t => e w t j)
      (by rintro rfl w hw; exact hx w (huw.1 hw))
      (by rintro rfl w hw; exact hb w (huw.1 hw))
      (fun hj w hw => he j hj w (huw.1 hw)) hchild
  refine ⟨T, hvw.trans hwt, hX, hB, he₀, ?_⟩
  intro w hw
  obtain ⟨h₁, h₂⟩ := hbudget w (hwt.1 hw)
  have hf : W.score A r ≤ T.score A r + flags X B j w := hflags w hw
  exact ⟨hsize.le.trans h₁, by unfold charge; linarith only [h₂, hf]⟩

end Unity.MiddleChildren
end
