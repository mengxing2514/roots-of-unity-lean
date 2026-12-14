module

public import UnityRelations.RoughWalk
public import UnityRelations.CentreCover

@[expose] public section

/-! Encode all visited centres by one fixed alphabet; a separator
switches to the next prescribed root. The code length is linear in
the number of centres, independent of the number of ambient rows. -/
namespace Unity.RoughForest

open Finset Relation
open scoped BigOperators Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  (E : X → X → Prop) (Δ : ℕ)

def neighbours (x : X) : Finset X := univ.filter (E x)

def move (x : X) (j : Fin Δ) : X :=
  if h : j.val < (neighbours E x).card then
    ((Fintype.equivFin ↥(neighbours E x)).symm
        (Fin.cast (Fintype.card_coe _).symm ⟨j.val,h⟩)).1
  else x

omit [DecidableEq X] in
theorem move_hits (hΔ : ∀ x, (neighbours E x).card ≤ Δ) {x y : X} (hxy : E x y) :
    ∃ j : Fin Δ, move E Δ x j = y := by
  let z : ↥(neighbours E x) := ⟨y,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  let j := Fintype.equivFin ↥(neighbours E x) z
  have hj : j.val < (neighbours E x).card := by simpa only [Fintype.card_coe] using j.isLt
  refine ⟨⟨j.val,hj.trans_le (hΔ _)⟩,?_⟩
  simp only [move,dite_eq_left hj]
  have he : Fin.cast (Fintype.card_coe (neighbours E x)).symm ⟨j.val,hj⟩ = j :=
    Fin.ext rfl
  rw [he,Equiv.symm_apply_apply]

def follow (x : X) (L : List (Fin Δ)) : List X :=
  match L with
  | [] => [x]
  | j :: L => x :: follow (move E Δ x j) L

omit [DecidableEq X] in
theorem follow_of_chain (hΔ : ∀ x, (neighbours E x).card ≤ Δ) {L : List X}
    (hL : L.IsChain E) {a : X} (ha : L.head? = some a) :
    ∃ v : List (Fin Δ), follow E Δ a v = L ∧ v.length + 1 = L.length := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x L ih =>
    have hx : x = a := by simpa using ha
    subst x
    cases L with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons y L =>
      have h := List.isChain_cons_cons.mp hL
      obtain ⟨j,hj⟩ := move_hits E Δ hΔ h.1
      obtain ⟨u,hu,hl⟩ := ih h.2 rfl
      exact ⟨j::u,by simp [follow,hj,hu],by simpa using congrArg Nat.succ hl⟩

def decodeFrom (x : X) (roots : List X) (word : List (Option (Fin Δ))) : List X :=
  match word with
  | [] => [x]
  | some j :: tail => x :: decodeFrom (move E Δ x j) roots tail
  | none :: tail =>
    x :: match roots with
    | [] => []
    | r :: rs => decodeFrom r rs tail

def decode (roots : List X) (word : List (Option (Fin Δ))) : Finset X :=
  match roots with
  | [] => ∅
  | r :: rs => (decodeFrom E Δ r rs word).toFinset

omit [DecidableEq X] in
theorem decode_append (x : X) (rs : List X) (u : List (Fin Δ))
    (w : List (Option (Fin Δ))) :
    decodeFrom E Δ x rs ((u.map some) ++ none :: w) =
      follow E Δ x u ++ (match rs with | [] => [] | r::rs => decodeFrom E Δ r rs w) := by
  induction u generalizing x with
  | nil => cases rs <;> rfl
  | cons i u ih =>
    simp only [List.map_cons,List.cons_append,decodeFrom,follow]
    simp only [ih]

/-- With costs charged to all rooted pieces together, one prescribed
word records their union. A root is counted only once per piece. -/
theorem code_cover (hΔ : ∀ x, (neighbours E x).card ≤ Δ) (hS : ∀ ⦃x y⦄, E x y → E y x)
    (r : List X) (U : X → Finset X)
    (hroot : ∀ a ∈ r, a ∈ U a)
    (hconn : ∀ a ∈ r, ∀ b ∈ U a,
      ReflTransGen (fun x y => x ∈ U a ∧ y ∈ U a ∧ E x y) a b) :
    ∃ w : List (Option (Fin Δ)),
      decode E Δ r w = r.toFinset.biUnion U ∧
      w.length + r.length ≤ 2 * (r.map (fun a => (U a).card)).sum := by
  induction r with
  | nil => exact ⟨[],by simp [decode],by simp⟩
  | cons r rs ih =>
    obtain ⟨L,hhead,hchain,hV,hL⟩ := RoughWalk.walk_cover E hS (U r) r
      (hroot r (List.mem_cons_self ..)) (hconn r (List.mem_cons_self ..))
    obtain ⟨v,hv,hvlen⟩ := follow_of_chain E Δ hΔ hchain hhead
    obtain ⟨w,hw,hlen⟩ := ih (fun a ha => hroot a (List.mem_cons_of_mem _ ha))
      (fun a ha => hconn a (List.mem_cons_of_mem _ ha))
    refine ⟨(v.map some) ++ none :: w,?_ ,?_⟩
    · change (decodeFrom E Δ r rs ((v.map some) ++ none :: w)).toFinset = _
      rw [decode_append,hv,List.toFinset_append,hV]
      cases rs
      · simp
      · simp [decode] at hw
        simp [hw]
    · simp only [List.length_append,List.length_map,List.length_cons,List.map_cons,List.sum_cons]
      have hcard : 0 < (U r).card := card_pos.mpr ⟨r,hroot r (List.mem_cons_self ..)⟩
      omega

end
end Unity.RoughForest
