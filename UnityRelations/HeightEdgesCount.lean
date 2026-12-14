module

public import UnityRelations.HeightEdgesRotate
public import UnityRelations.FiniteColour
public import UnityRelations.VariableMann
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Totient

@[expose] public section

/-! Lower and upper bounds on the number of edges through one. -/
noncomputable section
namespace Unity.HeightEdges
open Finset
open scoped Classical

variable {m y j A : ℕ}

/-- Only the size of a colour class is used from the independent set
bound. A colour class cannot contain a collision of digit sums. -/
theorem many_incident (hm : 0 < m) (ha : 1 ≤ A)
    (hgap : 4*A*(32*m.totient) < m)
    (hsmall : ∀ S : Finset ℂ, (∀ z ∈ S, z ^ m = 1) →
      Function.Injective (fun a : (z : S) → Fin (y+1) =>
        ∑ z : S, ((a z).val : ℂ) * (z : ℂ)) → S.card ≤ 32*m.totient) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ m ∧ A^(j-1) < (incident m y j 1).card := by
  by_contra! h
  have hdeg : FiniteColour.DegreeBound {S | Edge m y S} A := by
    intro v j hj
    rw [incident_set hm]
    refine ⟨(incident m y j v).finite_toSet,?_⟩
    rw [Set.ncard_coe_finset]
    apply (incident_le_one hm y j v).trans
    rcases (incident m y j 1).eq_empty_or_nonempty with he | ⟨S,hS⟩
    · rw [he,card_empty]; exact Nat.zero_le _
    obtain ⟨hedge,_,hc⟩ := (mem_incident hm).mp hS
    have hjm := card_le_card (hedge.subset hm)
    rw [hc,roots_card hm] at hjm
    exact h j hj hjm
  obtain ⟨c,hc⟩ := FiniteColour.exists_colouring {S | Edge m y S} A ha
    (fun _ h => Edge.size h hm) hdeg
  have hbound (i : Fin (4*A)) : ((roots m).filter fun z => c z = i).card ≤ 32*m.totient := by
    have hr : ∀ z ∈ (roots m).filter (fun z => c z = i), z ^ m = 1 :=
      fun _ hz => (mem_roots hm).mp (mem_filter.mp hz).1
    refine hsmall _ hr (sums_injective hr ?_)
    intro e hes he
    obtain ⟨x,hx,z,hz,hne⟩ := hc e he
    exact hne ((mem_filter.mp (hes hx)).2.trans (mem_filter.mp (hes hz)).2.symm)
  apply hgap.not_ge
  have he := sum_card_fiberwise_eq_card_filter (roots m) univ c
  simp only [mem_univ,filter_true,roots_card hm] at he
  refine he.symm.le.trans ?_
  exact (sum_le_sum (fun i _ => hbound i)).trans_eq (by simp)

/-- Each edge through one uses only roots whose orders divide the
primorial of its own size. -/
theorem incident_order (hm : 0 < m) {S : Finset ℂ} (hS : S ∈ incident m y j 1) :
    S ⊆ roots (primorial j) := by
  obtain ⟨⟨_,hr,b,hb,hz,hmin⟩,hone,rfl⟩ := (mem_incident hm).mp hS
  have h := Variable.mann (z := id) (b := fun x => (b x : ℚ)) hone rfl
    (fun z h => ⟨m,hm,hr z h⟩) (fun z h => Int.cast_ne_zero.mpr (hb z h).1)
    (by simpa only [id_eq,Rat.cast_intCast] using hz)
    (by simpa only [id_eq,Rat.cast_intCast] using hmin)
  intro z hz'
  exact (mem_roots (primorial_pos _)).mpr (h z hz')

/-- Removing the marked vertex leaves just j-1 choices from a bounded
set of roots. The resulting bound suffices to absorb two lost powers. -/
theorem incident_upper (hm : 0 < m) (y j : ℕ) :
    (incident m y j 1).card ≤ (4^j)^(j-1) := by
  have hcard : (incident m y j 1).card ≤
      (powersetCard (j-1) (roots (primorial j))).card := by
    apply card_le_card_of_injOn (fun S => S.erase 1)
    · intro S hS
      obtain ⟨_,hone,hj⟩ := (mem_incident hm).mp hS
      exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans (incident_order hm hS),
        (card_erase_of_mem hone).trans (by rw [hj])⟩
    · intro S hS T hT he
      have hi := congrArg (insert (1 : ℂ)) he
      rwa [insert_erase ((mem_incident hm).mp hS).2.1,insert_erase ((mem_incident hm).mp hT).2.1]
        at hi
  rw [card_powersetCard,roots_card (primorial_pos _)] at hcard
  exact hcard.trans ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (primorial_le_four_pow _) _))

end Unity.HeightEdges
end
