module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

@[expose] public section

/-! A connected set of centres is recorded by a walk that traverses each
new edge twice, with no per-row overhead. -/
namespace Unity.RoughWalk

open Finset Relation
open scoped Classical
noncomputable section

variable {X : Type*} [DecidableEq X] (E : X → X → Prop)

omit [DecidableEq X] in
private theorem splice {u v : X} {a b : List X} (huv : E u v) (hvu : E v u)
    (h : (a ++ u :: b).IsChain E) :
    (a ++ u :: v :: u :: b).IsChain E := by
  induction a with
  | nil => exact List.isChain_cons_cons.mpr ⟨huv,List.isChain_cons_cons.mpr ⟨hvu,h⟩⟩
  | cons t a ih =>
    cases a with
    | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h).1,
        List.isChain_cons_cons.mpr ⟨huv,List.isChain_cons_cons.mpr ⟨hvu,(List.isChain_cons_cons.mp h).2⟩⟩⟩
    | cons q a =>
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h).1,ih (List.isChain_cons_cons.mp h).2⟩

private theorem crossing (U V : Finset X) {a b : X} (ha : a ∈ U) (hb : b ∉ U)
    (h : ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ E x y) a b) :
    ∃ x ∈ U, ∃ y ∈ V, y ∉ U ∧ E x y := by
  induction h with
  | refl => exact False.elim (hb ha)
  | @tail x y _ hxy ih =>
    by_cases hx : x ∈ U
    · exact ⟨x,hx,y,hxy.2.1,hb,hxy.2.2⟩
    · exact ih hx

set_option maxHeartbeats 750000 in
theorem walk_cover (hS : ∀ ⦃x y⦄, E x y → E y x) (V : Finset X) (a : X) (ha : a ∈ V)
    (hc : ∀ b ∈ V, ReflTransGen (fun x y => x ∈ V ∧ y ∈ V ∧ E x y) a b) :
    ∃ L : List X, L.head? = some a ∧ L.IsChain E ∧ L.toFinset = V ∧
      L.length = 2*V.card - 1 := by
  have step (k : ℕ) (hk : k < V.card) :
      ∃ L : List X, L.head? = some a ∧ L.IsChain E ∧ L.toFinset ⊆ V ∧
        L.toFinset.card = k+1 ∧ L.length = 2*k+1 := by
    induction k with
    | zero => exact ⟨[a],by simp,by simp,by simpa using ha,by simp,rfl⟩
    | succ k ih =>
      obtain ⟨L,hhead,hchain,hsub,hcard,hlen⟩ := ih (Nat.lt_trans k.lt_succ_self hk)
      have han : a ∈ L.toFinset := by cases L <;> simp_all
      have hlt : L.toFinset.card < V.card := by omega
      have hdiff : (V \ L.toFinset).Nonempty := by
        apply Finset.sdiff_nonempty.mpr
        exact fun hh => (card_le_card hh).not_gt hlt
      obtain ⟨b,hb⟩ := hdiff
      have hba := mem_sdiff.mp hb
      obtain ⟨x,hx,y,hy,hyn,hxy⟩ := crossing E L.toFinset V han hba.2 (hc b hba.1)
      obtain ⟨p,q,hL⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hx)
      let J := p ++ x :: y :: x :: q
      have hc' : J.IsChain E := splice E hxy (hS hxy) (hL ▸ hchain)
      have hJ : J.toFinset = insert y L.toFinset := by
        rw [hL]
        ext u
        simp [J,List.mem_toFinset]
      have hd : J.head? = L.head? := by
        rw [hL]
        cases p <;> simp [J]
      refine ⟨J,hd.trans hhead,hc',?_ ,?_ ,?_⟩
      · rw [hJ]
        exact insert_subset hy hsub
      · rw [hJ,card_insert_of_notMem hyn,hcard]
      · simp [J]
        rw [hL] at hlen
        simp at hlen
        omega
  have hV : 0 < V.card := card_pos.mpr ⟨a,ha⟩
  obtain ⟨L,h₁,h₂,h₃,h₄,h₅⟩ := step (V.card-1) (by omega)
  exact ⟨L,h₁,h₂,eq_of_subset_of_card_le h₃ (by omega),by omega⟩

/-- Finite words of bounded length. Padding a word with a distinct
separator gives the uncomplicated combinatorial upper bound. -/
theorem word_bound {A : Type*} [Fintype A] (N : ℕ) :
    Nat.card {L : List A // L.length ≤ N} ≤ (Fintype.card A+1)^N := by
  let f : {L : List A // L.length ≤ N} → (Fin N → Option A) :=
    fun L i => L.1[i.val]?
  have hi : Function.Injective f := by
    intro L K h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · exact congrFun h ⟨i,hi⟩
    · have hL : L.1.length ≤ i := L.2.trans (le_of_not_gt hi)
      have hK : K.1.length ≤ i := K.2.trans (le_of_not_gt hi)
      simp [List.getElem?_eq_none_iff.mpr hL,List.getElem?_eq_none_iff.mpr hK]
  exact (Nat.card_le_card_of_injective f hi).trans_eq (by simp [Nat.card_eq_fintype_card])

end
end Unity.RoughWalk
