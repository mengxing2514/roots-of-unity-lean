module

public import UnityRelations.MiddleFlags
public import UnityRelations.LeafBookBatch

/-!
# Reading one set of flags

The zeroth child carries no terms. On every other child the simultaneous
flag estimate determines the source on each nonempty returned B row.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleChildren
open Unity.LeafBook Unity.MiddleScan Finset
open scoped Classical

variable {α τ : Type} [Fintype τ] {p : ℕ} [NeZero p]

variable {A : ℝ} {r H : ℕ}

theorem recover (A : ℝ) (r : ℕ) (V : Batch α H) (j : Fin p)
    (X B : α → τ → Row) (e : α → τ → Fin p)
    (hx : j = 0 → ∀ w ∈ V.s, ∀ t, X w t = 0)
    (hb : j = 0 → ∀ w ∈ V.s, ∀ t, B w t = 0)
    (he : 0 < j → ∀ w ∈ V.s, ∀ t, e w t < j)
    (hk : ∀ t, KnownRow V.s V.book (fun w => child (X w t) (B w t))) :
    ∃ W : Batch α H, V.Next W ∧ W.book.size = V.book.size ∧
      (∀ t, KnownRow W.s W.book (fun w => X w t)) ∧
      (∀ t, KnownRow W.s W.book (fun w => B w t)) ∧
      (∃ e₀ : τ → Fin p, ∀ w ∈ W.s, ∀ t, B w t ≠ 0 → e w t = e₀ t) ∧
      ∀ w ∈ W.s, V.score A r ≤ W.score A r +
        2 * (((2 : ℝ)⁻¹)^j.val * (∑ t, ((X w t).card : ℝ)) +
          (j.val : ℝ) * (∑ t, ((B w t).card : ℝ))) := by
  by_cases hj : j = 0
  · refine ⟨V, Batch.Next.refl _, rfl, ?_, ?_, ⟨fun _ => 0, ?_⟩, ?_⟩
    · exact fun t => (KnownRow.zero _ _).congr fun w hw => (hx hj w hw t).symm
    · exact fun t => (KnownRow.zero _ _).congr fun w hw => (hb hj w hw t).symm
    · exact fun w hw t h => False.elim (h (hb hj w hw t))
    · intro w hw
      simp [hx hj w hw, hb hj w hw]
  · have hj' : 0 < j := Fin.pos_iff_ne_zero.mpr hj
    obtain ⟨s, hs, hn, e₀, hX, hB, he₀, hp⟩ :=
      MiddleFlags.recover V.s V.book V.ne j hj' X B e (he hj') hk
    refine ⟨V.cut s hs hn, V.next_cut _ _ _, rfl, hX, hB, ⟨e₀, he₀⟩, ?_⟩
    intro w hw
    linarith only [V.cut_score (A := A) (r := r) s hs hn, hp w hw]

omit [NeZero p] in
theorem correction {V : Batch α H} (g : τ → ℂ)
    (B : α → τ → Fin p → Row) (j : Fin p)
    (hb : ∀ t i, i < j → KnownRow V.s V.book (fun w => B w t i)) :
    Known V.s V.book (fun w =>
      ∑ i ∈ univ.filter (· < j), ∑ t, g t * value (B w t i)) := by
  apply Known.sum (univ.filter (· < j)) (fun i w => ∑ t, g t * value (B w t i))
  intro i hi
  exact Known.sum univ (fun t w => g t * value (B w t i))
    (fun t _ => (hb t i (mem_filter.mp hi).2).value.mul (g t))

end Unity.MiddleChildren
end
