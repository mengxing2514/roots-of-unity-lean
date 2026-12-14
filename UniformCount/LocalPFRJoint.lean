import UniformCount.FiniteEntropyCode

/-! Joint entropy for indexed observations with possibly different value types. -/

open Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

variable {Ω α γ I : Type} {β : I → Type}

/-- Equality of expectations for all real tests on two observations. -/
def Independent (s : Finset Ω) (x : Ω → α) (y : Ω → γ) : Prop :=
  ∀ (f : α → ℝ) (g : γ → ℝ),
    mean s (fun w => f (x w) * g (y w)) =
      mean s (fun w => f (x w)) * mean s (fun w => g (y w))

private theorem mean_hit (s : Finset Ω) (x : Ω → α) (w : Ω) :
    mean s (fun u => if x u = x w then (1 : ℝ) else 0) =
      ((cell s x w).card : ℝ) / s.card := by
  rw [mean, Finset.sum_boole]
  rfl

theorem Independent.ent_pair_eq {s : Finset Ω} {x : Ω → α} {y : Ω → γ}
    (h : Independent s x y) :
    ent s (fun w => (x w, y w)) = ent s x + ent s y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let p := fun w => (x w, y w)
  have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hm : mean s (fun w => bitLog (cell s p w).card) = mean s
      (fun w => bitLog (cell s x w).card + bitLog (cell s y w).card - bitLog s.card) := by
    apply mean_congr
    intro w hw
    have he := h (fun a => if a = x w then (1 : ℝ) else 0)
      (fun b => if b = y w then (1 : ℝ) else 0)
    have hind : (fun u => (if x u = x w then (1 : ℝ) else 0) *
          (if y u = y w then (1 : ℝ) else 0)) =
        (fun u => @ite ℝ (p u = p w) (Classical.propDecidable _) 1 0) := by
      funext u
      by_cases hx : x u = x w <;> simp [p, hx]
    rw [hind, mean_hit, mean_hit, mean_hit, div_mul_div_comm,
      div_eq_div_iff hs0 (mul_ne_zero hs0 hs0), ← mul_assoc] at he
    have hl := congrArg Real.log (mul_right_cancel₀ hs0 he)
    have hc {δ : Type} (f : Ω → δ) : ((cell s f w).card : ℝ) ≠ 0 := by
      exact_mod_cast (cell_nonempty f hw).card_pos.ne'
    rw [Real.log_mul (hc p) hs0, Real.log_mul (hc x) (hc y)] at hl
    unfold bitLog
    rw [← add_div, ← sub_div]
    exact congrArg (· / Real.log 2) (eq_sub_of_add_eq hl)
  change ent s p = ent s x + ent s y
  rw [ent, hm, mean_sub, mean_add, mean_const hs, ent, ent]
  ring

/-- Package a family of observations indexed by the subtype of a finite set. -/
def collect (f : ∀ i, Ω → β i) (t : Finset I) (w : Ω) (i : ↥t) : β i.val :=
  f i.val w

theorem collect_eq_iff (f : ∀ i, Ω → β i) (t : Finset I) (u v : Ω) :
    collect f t u = collect f t v ↔ ∀ i ∈ t, f i u = f i v :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩

theorem ent_collect_empty (s : Finset Ω) (f : ∀ i, Ω → β i) :
    ent s (collect f ∅) = 0 :=
  ent_eq_zero_of_constant fun u _ v _ =>
    (collect_eq_iff f _ u v).mpr (by simp)

theorem ent_collect_insert (s : Finset Ω) (f : ∀ i, Ω → β i) (t : Finset I) (i : I) :
    ent s (collect f (insert i t)) = ent s (fun w => (f i w, collect f t w)) := by
  apply ent_eq_of_iff
  intro u _ v _
  simp only [collect_eq_iff, Finset.forall_mem_insert, Prod.mk.injEq]

theorem ent_collect_le_sum (s : Finset Ω) (f : ∀ i, Ω → β i) (t : Finset I) :
    ent s (collect f t) ≤ ∑ i ∈ t, ent s (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [ent_collect_empty]
  | @insert i t hi ih =>
    rw [ent_collect_insert, Finset.sum_insert hi]
    exact (ent_pair_le_add s (f i) (collect f t)).trans (add_le_add_right ih _)

theorem ent_le_sum_of_factors {s : Finset Ω} (f : ∀ i, Ω → β i) (t : Finset I)
    {x : Ω → α} (h : ∀ u ∈ s, ∀ v ∈ s, (∀ i ∈ t, f i u = f i v) → x u = x v) :
    ent s x ≤ ∑ i ∈ t, ent s (f i) :=
  (ent_le_of_factors (y := collect f t) fun u hu v hv he =>
    h u hu v hv ((collect_eq_iff f t u v).mp he)).trans (ent_collect_le_sum s f t)

theorem ent_collect_eq_sum (s : Finset Ω) (f : ∀ i, Ω → β i) (t : Finset I)
    (h : ∀ i ∈ t, ∀ u ⊆ t, i ∉ u → Independent s (f i) (collect f u)) :
    ent s (collect f t) = ∑ i ∈ t, ent s (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [ent_collect_empty]
  | @insert i t hi ih =>
    have ht := Finset.subset_insert i t
    rw [ent_collect_insert, Finset.sum_insert hi,
      (h i (mem_insert_self _ _) t ht hi).ent_pair_eq]
    rw [ih (fun j hj u hu hju => h j (ht hj) u (hu.trans ht) hju)]

end
end UniformCount.LocalPFR
