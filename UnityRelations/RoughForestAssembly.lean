module

public import UnityRelations.RoughForest
public import UnityRelations.RoughRecords

@[expose] public section
namespace Unity.RoughForestAssembly

open Finset Relation CentreCover
open scoped BigOperators Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]

omit [Fintype X] in
theorem components_card (C : Finset X) (r : ℝ) :
    (∑ A ∈ C.image (component C r), A.card) = C.card := by
  let J := C.image (component C r)
  have hdis : (J : Set (Finset X)).PairwiseDisjoint id := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    exact hne ((component_eq_of_mem hx).symm.trans (component_eq_of_mem hy))
  have hU : J.biUnion id = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
      exact (mem_component.mp hxA).1
    · intro hx
      exact mem_biUnion.mpr ⟨component C r x,mem_image_of_mem _ hx,mem_component.mpr ⟨hx,.refl⟩⟩
  exact (card_biUnion hdis).symm.trans (congrArg Finset.card hU)

theorem rooted_encoding (Y C W : Finset X) (hCY : C ⊆ Y) (r : ℝ) (Δ : ℕ)
    (hΔ : ∀ x, ((univ : Finset X).filter (fun y => dist x y ≤ r)).card ≤ Δ) :
    ∃ U ⊆ Y, ∃ V ⊆ W, ∃ w : List (Option (Fin Δ)),
      U.card ≤ (freeComponents C W r).card ∧ V.card ≤ C.card ∧
      w.length ≤ 4*C.card ∧
      C ⊆ RoughForest.decode (fun x y : X => dist x y ≤ r) Δ (U∪V).toList w := by
  let J := C.image (component C r)
  let Jf := J.filter (· ∈ freeComponents C W r)
  let Jo := J.filter (· ∉ freeComponents C W r)
  let E (x y : X) := dist x y ≤ r
  have hJ (A : ↥J) : ∃ a ∈ C, component C r a = A.val := mem_image.mp A.property
  choose rep hrep hre using hJ
  have hrmem (A : ↥J) : rep A ∈ A.val := by
    rw [← hre A]
    exact mem_component.mpr ⟨hrep A,.refl⟩
  have roots (A : ↥J) : ∃ o : X,
      (A.val ∈ freeComponents C W r → o=rep A) ∧
      (A.val ∉ freeComponents C W r → o ∈ W ∧ ∃ c ∈ A.val, E o c) := by
    by_cases he : A.val ∈ freeComponents C W r
    · exact ⟨rep A,fun _ => rfl,fun h => (h he).elim⟩
    · rw [mem_freeComponents] at he
      have H : ¬ ∀ c ∈ A.val, ∀ w ∈ W, r < dist c w := fun h => he ⟨⟨rep A,hrep A,hre A⟩,h⟩
      push Not at H
      obtain ⟨c,hc,o,ho,hd⟩ := H
      exact ⟨o,fun hf => (he (mem_freeComponents.mp hf)).elim,fun _ =>
        ⟨ho,c,hc,(dist_comm o c).trans_le hd⟩⟩
  choose rt hrtf hrto using roots
  let F : Finset ↥J := J.attach.filter (fun A => A.val ∈ freeComponents C W r)
  let O : Finset ↥J := J.attach.filter (fun A => A.val ∉ freeComponents C W r)
  let U := F.image rt
  let V := O.image rt
  let A := U∪V
  have hU : U ⊆ Y := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [hrtf j (mem_filter.mp hj).2]
    exact hCY (hrep j)
  have hV : V ⊆ W := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (hrto j (mem_filter.mp hj).2).1
  have hU' : U.card ≤ (freeComponents C W r).card := by
    refine card_image_le.trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
    intro j hj
    exact (mem_filter.mp hj).2
  have hJ' : J.card ≤ C.card := card_image_le
  have hV' : V.card ≤ C.card := card_image_le.trans
    ((card_le_card (filter_subset _ _)).trans ((show J.attach.card = J.card by simp).le.trans hJ'))
  have hA : A = J.attach.image rt := by
    ext x
    simp only [A,U,V,mem_union,mem_image,F,O,mem_filter,mem_attach,true_and]
    constructor
    · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩) <;> exact ⟨_,rfl⟩
    · rintro ⟨j,rfl⟩
      by_cases hj : j.val ∈ freeComponents C W r
      · exact .inl ⟨j,hj,rfl⟩
      · exact .inr ⟨j,hj,rfl⟩
  have hA' : A.card ≤ C.card := by rw [hA]; exact card_image_le.trans ((show J.attach.card = J.card by simp).le.trans hJ')
  let piece (a : X) := insert a ((J.attach.filter (fun j => rt j = a)).biUnion Subtype.val)
  have hP (a : X) : a ∈ piece a := mem_insert_self ..
  have contained (j : ↥J) {a : X} (hja : rt j = a) : j.val ⊆ piece a := by
    intro x hx
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_attach J j,hja⟩,hx⟩)
  have paths (j : ↥J) (a : X) (ha : rt j = a) {b c : X} (hb : b ∈ j.val) (hc : c ∈ j.val) :
      ReflTransGen (fun x y => x ∈ piece a ∧ y ∈ piece a ∧ E x y) b c := by
    have h := hc
    rw [← hre j,← component_eq_of_mem (hre j ▸ hb)] at h
    obtain ⟨_,hp⟩ := mem_component.mp h
    have hcomponent : component C r b = j.val :=
      (component_eq_of_mem (hre j ▸ hb)).trans (hre j)
    induction hp with
    | refl => exact .refl
    | @tail u v hup huv ih =>
      have hu : u ∈ j.val := hcomponent ▸ (mem_component.mpr ⟨huv.1,hup⟩)
      have hv : v ∈ j.val := hcomponent ▸ (mem_component.mpr ⟨huv.2.1,hup.tail huv⟩)
      exact (ih hu (mem_component.mpr ⟨huv.1,hup⟩) huv.1).tail ⟨contained j ha hu,contained j ha hv,huv.2.2⟩
  have conn (a : X) (b : X) (hb : b ∈ piece a) :
      ReflTransGen (fun x y => x ∈ piece a ∧ y ∈ piece a ∧ E x y) a b := by
    rcases mem_insert.mp hb with rfl|hb
    · exact .refl
    · obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hb
      have ha := (mem_filter.mp hj).2
      by_cases hf : j.val ∈ freeComponents C W r
      · have he := (hrtf j hf).symm.trans ha
        exact paths j a ha (he ▸ hrmem j) hy
      · obtain ⟨_,c,hc,hd⟩ := hrto j hf
        exact (paths j a ha hc hy).head ⟨hP a,contained j ha hc,ha ▸ hd⟩
  obtain ⟨w,hw,hwL⟩ := RoughForest.code_cover E Δ hΔ
    (fun x y h => (dist_comm y x).trans_le h) A.toList piece
    (fun a _ => hP a) (fun a _ b => conn a b)
  have hcard : (∑ a ∈ A, (piece a).card) ≤ 2*C.card := by
    calc
      _ ≤ ∑ a ∈ A, (1+ ∑ j ∈ J.attach with rt j = a, j.val.card) := by
        apply sum_le_sum
        intro a _
        have h₁ := card_insert_le a ((J.attach.filter (fun j => rt j = a)).biUnion Subtype.val)
        have h₂ := card_biUnion_le (s := J.attach.filter (fun j => rt j = a)) (t := Subtype.val)
        dsimp [piece]
        omega
      _ = A.card + ∑ j ∈ J.attach, j.val.card := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
        have h := sum_fiberwise_of_maps_to (s := J.attach) (t := A)
          (fun j hj => hA.symm ▸ mem_image_of_mem rt hj) (fun j : ↥J => j.val.card)
        rw [h]
        rfl
      _ ≤ _ := by
        have he : ∑ j ∈ J.attach, j.val.card = C.card :=
          (sum_attach J Finset.card).trans (components_card C r)
        rw [he]
        omega
  have hW : w.length ≤ 4*C.card := by
    have he : (A.toList.map fun a => (piece a).card).sum = ∑ a ∈ A, (piece a).card := by
      simp
    rw [he] at hwL
    omega
  refine ⟨U,hU,V,hV,w,hU',hV',hW,?_⟩
  change C ⊆ RoughForest.decode E Δ A.toList w
  rw [hw,Finset.toList_toFinset]
  intro x hx
  let j : ↥J := ⟨component C r x,mem_image_of_mem _ hx⟩
  have hj : x ∈ j.val := mem_component.mpr ⟨hx,.refl⟩
  exact mem_biUnion.mpr ⟨rt j,hA.symm ▸ mem_image_of_mem _ (mem_attach J j),contained j rfl hj⟩

end
end Unity.RoughForestAssembly
