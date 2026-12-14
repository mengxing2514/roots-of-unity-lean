module

public import UnityRelations.MiddleGoal
public import UnityRelations.MiddleBaseSelect
public import UnityRelations.MiddleFlagsRows

/-! # The base case of the middle prime induction -/

@[expose] public section
noncomputable section
namespace Unity.MiddleBase
open Unity.MiddleRoutes Unity.MiddleScan Unity.MiddleGoal Unity.LeafBook Finset
open scoped Classical

variable {α τ : Type} [Fintype τ] {A K : ℝ} {r H n d : ℕ}

private def active (w : τ → ℕ) : Finset τ := univ.filter fun i => 0 < w i

private theorem mem_active {w : τ → ℕ} {i : τ} : i ∈ active w ↔ 0 < w i := by
  simp [active]

private theorem restrict_sum {D : Type} [AddCommMonoid D] (w : τ → ℕ) (f : τ → D)
    (hf : ∀ i, w i = 0 → f i = 0) :
    (∑ i : ↥(active w), f i) = ∑ i, f i := by
  rw [← sum_subtype (active w) (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) fun i _ hi =>
    hf i (Nat.eq_zero_of_not_pos (fun h => hi (mem_active.mpr h)))

private theorem active_card (w : τ → ℕ) : Fintype.card ↥(active w) ≤ ∑ i, w i := by
  calc
    _ = ∑ _i : ↥(active w), 1 := by simp
    _ ≤ ∑ i : ↥(active w), w i :=
      sum_le_sum fun i _ => mem_active.mp i.property
    _ = _ := restrict_sum w w (fun _ h => h)

/-- After the exact row sizes have been fixed, omit empty rows from the
leaf problem. Their empty registers remain available on every subfamily. -/
private theorem fixed (h : Leaf A K r H n d) (U : Batch α H) (g : τ → ℂ)
    (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (L : α → τ → Row) (w : τ → ℕ)
    (hw : ∀ x ∈ U.s, ∀ i, (L x i).card = w i)
    (hz : ∀ x ∈ U.s, ∀ i, ∀ z ∈ L x i,
      z.1 ^ d = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H)
    (hn : ∀ x ∈ U.s, ∀ i, NoZero (L x i))
    (b : U.book.I → ℂ) (β : ℂ)
    (he : ∀ x ∈ U.s, form U.book b x + (∑ i, g i * value (L x i)) = β) :
    ∃ V : Batch α H, U.Next V ∧ (∀ i, KnownRow V.s V.book (fun x => L x i)) ∧
      V.book.size ≤ U.book.size + (∑ i, w i) ∧
      U.score A r ≤ V.score A r + K * ((∑ i, w i : ℕ) : ℝ) := by
  have hzero (x : α) (hx : x ∈ U.s) (i : τ) (h0 : w i = 0) : L x i = 0 :=
    Multiset.card_eq_zero.mp ((hw x hx i).trans h0)
  have hempty (V : Batch α H) (hV : V.s ⊆ U.s) (i : τ) (h0 : w i = 0) :
      KnownRow V.s V.book (fun x => L x i) :=
    (KnownRow.zero _ _).congr fun x hx => (hzero x (hV hx) i h0).symm
  by_cases hm : (∑ i, w i) = 0
  · refine ⟨U, Batch.Next.refl _, ?_, by simp [hm], by simp [hm]⟩
    intro i
    have hi := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact hempty _ (Subset.refl _) i (by omega)
  let f (i : ↥(active w)) := g i
  let R (x : α) (i : ↥(active w)) := L x i
  have hv (x : α) (hx : x ∈ U.s) : LeafHeavy.Valid d H (∑ i, w i) (R x) := by
    refine ⟨fun i z hz' => (hz x hx i z hz').1, fun i z hz' => (hz x hx i z hz').2, ?_⟩
    exact (sum_congr rfl (fun i _ => hw x hx i.val)).trans (restrict_sum w w (fun _ h => h))
  have he' (x : α) (hx : x ∈ U.s) :
      form U.book b x + (∑ i, f i * value (R x i)) = β := by
    have hr := restrict_sum w (fun i => g i * value (L x i))
      (fun i h0 => by simp [hzero x hx i h0, value])
    exact (congrArg (form U.book b x + ·) hr).trans (he x hx)
  obtain ⟨V, hV, hrow, hsize, hscore⟩ := h U f (hi.comp Subtype.val_injective)
    (fun i => hg i) R (fun i => w i) _ (Nat.pos_of_ne_zero hm) (active_card w) hv
    (fun x hx i => hw x hx i) (fun x hx i => hn x hx i) b β he'
  refine ⟨V, hV, ?_, hsize, hscore⟩
  intro i
  by_cases hp : 0 < w i
  · exact hrow ⟨i, mem_active.mpr hp⟩
  · exact hempty _ hV.1 i (Nat.eq_zero_of_not_pos hp)

/-- No middle prime remains. The size selection uses one unit per slot,
and the leaf estimate charges only the occupied slots. -/
theorem base (h : Leaf A K r H n d) : Node A K 1 r H n 1 d := by
  intro α τ _ U g hi hg E _ L hp hz hn b β he
  obtain ⟨T, ht, hne, w, hw, hlog⟩ := select U E L hp
  let W := U.cut T ht hne
  have hcut : U.Next W := U.next_cut T ht hne
  have hscore : U.score A r ≤ W.score A r + mass E := by
    have hdiff : U.score A r - W.score A r = Real.log U.s.card - Real.log T.card :=
      U.cut_score T ht hne
    linarith only [hdiff, hlog]
  have hv (x : α) (hx : x ∈ W.s) (i : τ) (z : Letter) (hz' : z ∈ L x i) :
      z.1 ^ d = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H := by
    simpa only [one_mul] using hz x (ht hx) i z hz'
  obtain ⟨V, hV, hrow, hsize, hleaf⟩ :=
    fixed h W g hi hg L w hw hv (fun x hx => hn x (ht hx)) b β (fun x hx => he x (ht hx))
  refine ⟨V, hcut.trans hV, hrow, ?_⟩
  intro x hx
  have hw' : width (L x) = ∑ i, w i := sum_congr rfl (fun i _ => hw x (hV.1 hx) i)
  rw [hw', one_mul]
  exact ⟨hsize, hscore.trans (add_le_add hleaf le_rfl)⟩

end Unity.MiddleBase
end
