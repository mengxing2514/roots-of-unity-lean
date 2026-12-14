module

public import UnityRelations.LeafBookBatch

/-!
# Ordered iteration of the child updates

At a prefix the rows already recovered are still known in the new
book. The cost and number of variables are bounded on every surviving
sample, so their estimates can be added at the next step.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleChildren
open Unity.LeafBook Unity.MiddleScan Finset
open scoped Classical

variable {α τ : Type} [Fintype τ] {p : ℕ} [NeZero p]

variable {A : ℝ} {r H : ℕ}

omit [Fintype τ] in
theorem traverse (U : Batch α H) (A : ℝ) (r : ℕ)
    (X B : α → τ → Fin p → Row) (e : α → τ → Fin p → Fin p)
    (size : Fin p → α → ℕ) (price : Fin p → α → ℝ)
    (step : ∀ (j : Fin p) (V : Batch α H), U.Next V →
      (∀ t i, i < j → KnownRow V.s V.book (fun w => B w t i)) →
      ∃ W : Batch α H, V.Next W ∧
        (∀ t, KnownRow W.s W.book (fun w => X w t j)) ∧
        (∀ t, KnownRow W.s W.book (fun w => B w t j)) ∧
        (∃ a : τ → Fin p, ∀ w ∈ W.s, ∀ t, B w t j ≠ 0 → e w t j = a t) ∧
        ∀ w ∈ W.s, W.book.size ≤ V.book.size + size j w ∧
          V.score A r ≤ W.score A r + price j w) :
    ∃ V : Batch α H, U.Next V ∧
      (∀ t j, KnownRow V.s V.book (fun w => X w t j)) ∧
      (∀ t j, KnownRow V.s V.book (fun w => B w t j)) ∧
      (∃ a : τ → Fin p → Fin p, ∀ w ∈ V.s, ∀ t j, B w t j ≠ 0 → e w t j = a t j) ∧
      ∀ w ∈ V.s, V.book.size ≤ U.book.size + ∑ j, size j w ∧
        U.score A r ≤ V.score A r + ∑ j, price j w := by
  let J (l : ℕ) : Finset (Fin p) := univ.filter fun j => j.val < l
  have hvisit (l : ℕ) (hl : l ≤ p) :
      ∃ V : Batch α H, U.Next V ∧
        (∀ t (j : Fin p), j.val < l → KnownRow V.s V.book (fun w => X w t j)) ∧
        (∀ t (j : Fin p), j.val < l → KnownRow V.s V.book (fun w => B w t j)) ∧
        (∃ a : τ → Fin p → Fin p,
          ∀ w ∈ V.s, ∀ t (j : Fin p), j.val < l → B w t j ≠ 0 → e w t j = a t j) ∧
        ∀ w ∈ V.s, V.book.size ≤ U.book.size + ∑ j ∈ J l, size j w ∧
          U.score A r ≤ V.score A r + ∑ j ∈ J l, price j w := by
    induction l with
    | zero =>
      refine ⟨U, Batch.Next.refl _, ?_, ?_, ⟨fun _ _ => 0, ?_⟩, ?_⟩ <;> simp [J]
    | succ l ih =>
      let j : Fin p := ⟨l, hl⟩
      obtain ⟨V, huv, hx, hb, ⟨a, ha⟩, hprev⟩ := ih (by omega)
      obtain ⟨W, hvw, hx', hb', ⟨a', ha'⟩, hstep⟩ :=
        step j V huv (fun t i hi => hb t i hi)
      have eq_or (i : Fin p) (hi : i.val < l+1) : i = j ∨ i.val < l := by
        change i = (⟨l, hl⟩ : Fin p) ∨ _
        by_cases hi' : i.val = l
        · exact Or.inl (Fin.ext hi')
        · exact Or.inr (by omega)
      refine ⟨W, huv.trans hvw, ?_, ?_, ⟨fun t i => if i = j then a' t else a t i, ?_⟩, ?_⟩
      · intro t i hi
        rcases eq_or i hi with rfl | hi'
        · exact hx' t
        · exact hvw.row (hx t i hi')
      · intro t i hi
        rcases eq_or i hi with rfl | hi'
        · exact hb' t
        · exact hvw.row (hb t i hi')
      · intro w hw t i hi hne
        by_cases hij : i = j
        · subst i
          exact (ha' w hw t hne).trans (by simp)
        · simp only [ite_eq_right hij]
          exact ha w (hvw.1 hw) t i ((eq_or i hi).resolve_left hij) hne
      · intro w hw
        have he : J (l+1) = insert j (J l) := by
          ext i
          simp only [J, mem_insert, mem_filter, mem_univ, true_and]
          exact ⟨eq_or i, fun h => h.elim (fun heq => heq.symm ▸ (show j.val < l+1 from Nat.lt_succ_self l))
            (fun hlt => Nat.lt_succ_of_lt hlt)⟩
        have hnj : j ∉ J l := by simp [J, j]
        rw [he, sum_insert hnj, sum_insert hnj]
        obtain ⟨h1, h2⟩ := hprev w (hvw.1 hw)
        obtain ⟨h3, h4⟩ := hstep w hw
        exact ⟨by omega, by linarith only [h2, h4]⟩
  obtain ⟨V, hv, hx, hb, ⟨a, ha⟩, hsum⟩ := hvisit p le_rfl
  have he : J p = univ := filter_true_of_mem fun i _ => i.isLt
  rw [he] at hsum
  exact ⟨V, hv, fun t j => hx t j j.isLt, fun t j => hb t j j.isLt,
    ⟨a, fun w hw t j => ha w hw t j j.isLt⟩, hsum⟩

end Unity.MiddleChildren
end
