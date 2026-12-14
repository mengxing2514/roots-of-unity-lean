module

public import UnityRelations.RationalBasesChoices
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplying the extension counts along the tree of ordered independent tuples. -/

@[expose] public section
noncomputable section

namespace Unity.Variable.BasisCount
open Finset Submodule Module Unity.FieldAxes
open scoped Classical

variable {n q i : ℕ}

theorem branch (V : Finset (Fin i → ℂ)) (P : (Fin (i + 1) → ℂ) → Prop) (t : ℝ)
    (h : ∀ v ∈ V, ∃ S : Finset ℂ, t ≤ S.card ∧ ∀ x ∈ S, P (Fin.cons x v)) :
    ∃ W : Finset (Fin (i + 1) → ℂ), (V.card : ℝ) * t ≤ W.card ∧ ∀ w ∈ W, P w := by
  choose! S hc hp using h
  let A := fun v => (S v).image (fun x => (Fin.cons x v : Fin (i + 1) → ℂ))
  have hd : (V : Set (Fin i → ℂ)).PairwiseDisjoint A := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro w hwu hwv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hwu
    obtain ⟨y, _, he⟩ := mem_image.mp hwv
    exact huv (Fin.cons_inj.mp he).2.symm
  refine ⟨V.biUnion A, ?_, ?_⟩
  · rw [card_biUnion hd, Nat.cast_sum]
    calc
      _ = ∑ _v ∈ V, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        unfold A
        rw [card_image_of_injective _ (Fin.cons_left_injective (α := fun _ => ℂ) v)]
        exact hc v hv
  · intro w hw
    obtain ⟨v, hv, hw⟩ := mem_biUnion.mp hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact hp v hv x hx

theorem prefixes (C : Seed n) (T : Rows n q) (hn : 0 < n) (hq : q.Prime) (i : ℕ) :
    ∃ V : Finset (Fin i → ℂ),
      (((q - 1) * n.totient).descFactorial i : ℝ) * ((n : ℝ) / n.totient) ^ i ≤ V.card ∧
      ∀ v ∈ V, (∀ j, T.Allowed (v j)) ∧ LinearIndependent ℚ v := by
  induction i with
  | zero =>
    refine ⟨{(Fin.elim0 : Fin 0 → ℂ)}, by simp, fun v _ => ⟨fun j => j.elim0, ?_⟩⟩
    exact linearIndependent_empty_type
  | succ i ih =>
    obtain ⟨V, hc, hp⟩ := ih
    let t := (((q - 1) * n.totient - i : ℕ) : ℝ) * ((n : ℝ) / n.totient)
    let P := fun v : Fin (i + 1) → ℂ => (∀ j, T.Allowed (v j)) ∧ LinearIndependent ℚ v
    have h (v) (hv : v ∈ V) : ∃ S : Finset ℂ, t ≤ S.card ∧ ∀ x ∈ S, P (Fin.cons x v) := by
      obtain ⟨S, hs, ha⟩ := available C T hn hq v
      refine ⟨S, hs, fun x hx => ⟨?_, (hp v hv).2.finCons (ha x hx).2⟩⟩
      intro j
      cases j using Fin.cases with
      | zero => exact (ha x hx).1
      | succ j => simpa only [Fin.cons_succ] using (hp v hv).1 j
    obtain ⟨W, hw, hh⟩ := branch V P t h
    refine ⟨W, ?_, hh⟩
    have ht : 0 ≤ t := by unfold t; positivity
    apply le_trans _ ((mul_le_mul_of_nonneg_right hc ht).trans hw)
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    unfold t
    exact le_of_eq (by ring)

end Unity.Variable.BasisCount
