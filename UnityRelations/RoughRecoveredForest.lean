module

public import UnityRelations.RoughMiddleRecover

@[expose] public section
namespace Unity.RoughRecoveredForest

open Finset Real CyclotomicBox RoughEmbedding RoughMiddleData RoughGeometry RoughLocalized CentreCover
open Relation
open scoped BigOperators Classical InnerProductSpace
noncomputable section

variable {P Q W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype W] [DecidableEq W] (s : P → ℕ) (m : Q → ℕ)
  [PseudoMetricSpace (X W m)]

def visited (r : ℝ) (Δ : ℕ) (F U : Finset (X W m)) (w : List (Option (Fin Δ))) : Finset (X W m) :=
  letI : DecidableEq (X W m) := Classical.decEq _
  RoughForest.decode (fun x y => dist x y ≤ 5*r) Δ (F∪U).toList w

def reduced (A : Finset (Z W s m)) (U : Finset (X W m))
    (r : ℝ) (Δ : ℕ) (F V : Finset (X W m)) (w : List (Option (Fin Δ))) : Finset (Z W s m) :=
  A.filter (fun z => z.1 ∈ window (A.image Prod.fst) U (visited m r Δ F V w) r)

private theorem decodeFrom_length_le {α : Type} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) (Δ : ℕ) (x : α) (rs : List α) (u : List (Option (Fin Δ))) :
    (RoughForest.decodeFrom E Δ x rs u).length ≤ u.length+1 := by
  induction u generalizing x rs with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | some i =>
      simp only [RoughForest.decodeFrom,List.length_cons]
      exact Nat.succ_le_succ (ih _ _)
    | none =>
      cases rs with
      | nil => simp [RoughForest.decodeFrom]
      | cons y rs =>
        simp only [RoughForest.decodeFrom,List.length_cons]
        exact Nat.succ_le_succ (ih _ _)

omit [DecidableEq W] in
theorem visited_card (r : ℝ) (Δ : ℕ) (F U : Finset (X W m)) (w : List (Option (Fin Δ))) :
    (visited m r Δ F U w).card ≤ w.length+1 := by
  unfold visited RoughForest.decode
  split
  · simp
  · rename_i x xs he
    let _ : DecidableEq (X W m) := Classical.decEq _
    let P := RoughForest.decodeFrom (fun a b : X W m => dist a b ≤ 5*r) Δ x xs w
    have hh : (P.toFinset).card ≤ P.length :=
      Multiset.toFinset_card_le (↑P : Multiset (X W m))
    exact hh.trans (decodeFrom_length_le _ _ _ _ _)

theorem reduced_card (A : Finset (Z W s m)) (U : Finset (X W m)) {r : ℝ}
    (Δ G : ℕ) (F V : Finset (X W m)) (w : List (Option (Fin Δ)))
    (hball : ∀ y : X W m, ((A.image Prod.fst).filter (fun x => dist y x ≤ 2*r)).card ≤ G) :
    (reduced s m A U r Δ F V w).card ≤ (U.card + (w.length+1)*G) * Fintype.card (Digits s) := by
  let Y := A.image Prod.fst
  let T := visited m r Δ F V w
  let L := window Y U T r
  have hL : L.card ≤ U.card+(w.length+1)*G := by
    let _ : DecidableEq (X W m) := Classical.decEq _
    have hreg : region Y (2*r) T = T.biUnion (fun y => Y.filter (fun x => dist y x ≤ 2*r)) := by
      ext x
      simp only [mem_region,mem_biUnion,mem_filter]
      constructor
      · exact fun ⟨hx,y,hy,h⟩ => ⟨y,hy,hx,h⟩
      · exact fun ⟨y,hy,hx,h⟩ => ⟨hx,y,hy,h⟩
    unfold L window
    rw [hreg]
    have ht := (card_biUnion_le (s := T) (t := fun y => Y.filter (fun x => dist y x ≤ 2*r))).trans
      (sum_le_card_nsmul _ _ _ (fun y _ => hball y))
    exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card inter_subset_right)
      (ht.trans (Nat.mul_le_mul_right _ (visited_card m r Δ F V w))))
  let fibres (x : X W m) : Finset (Z W s m) :=
    univ.map ⟨fun y => (x,y),fun _ _ he => congrArg Prod.snd he⟩
  have hsub : reduced s m A U r Δ F V w ⊆ L.biUnion fibres := by
    intro z hz
    exact mem_biUnion.mpr ⟨z.1,(mem_filter.mp hz).2,mem_map.mpr ⟨z.2,mem_univ _,rfl⟩⟩
  calc
    _ ≤ (L.biUnion fibres).card := card_le_card hsub
    _ ≤ ∑ x ∈ L, (fibres x).card := card_biUnion_le
    _ = L.card*Fintype.card (Digits s) := by simp [fibres]
    _ ≤ _ := Nat.mul_le_mul_right _ hL

theorem forest_recovery (A : Finset (Z W s m)) (c : C W s m) (o : X W m)
    (U : Finset (X W m)) (hU : o∈U) (hProper : Proper s m c o)
    (hs : ∀ p, 0 < s p) (hm : ∀ p, 0 < m p)
    (hp : ∀ p, (Sum.elim s m p+1).Prime)
    (hco : ∀ p q, p ≠ q → (Sum.elim s m p+1).Coprime (Sum.elim s m q+1))
    (hA : support s m c ⊆ A)
    {r L H D M E T : ℝ} (hr : 0 ≤ r) (hL : r < L)
    (hmetric : ∀ x y : X W m, dist x y = posDist m L x y)
    (hH : 0 < H) (hD : 0 < D) (hM : 0 < M) (hE : 0 ≤ E) (hE' : E ≤ 1/2) (hT : 0 ≤ T)
    (he : H*M*(E+H*T*M) < 1)
    (hc : ∀ z, |(c z:ℝ)| ≤ H)
    (hnear : ∀ x ∈ occupied s m c, x ∉ U →
      ‖corr (RoughLocalized.entry m) (rowVector s m c)
        (CentreCover.near (occupied s m c) r x) x‖ ≤ E)
    (hfar : ∀ x y : X W m, r < dist x y → |RoughLocalized.entry m x y| ≤ T)
    (hoff : ∀ x y : X W m, x ≠ y → |RoughLocalized.entry m x y| ≤ 2/D)
    (Δ : ℕ) (hΔ : ∀ x : X W m, ((univ : Finset (X W m)).filter (fun y => dist x y ≤ 5*r)).card ≤ Δ) :
    ∃ F ⊆ A.image Prod.fst, ∃ V ⊆ U, ∃ w : List (Option (Fin Δ)),
      (F.card:ℝ) ≤ (support s m c).card/M ∧
      (V.card:ℝ) ≤ 4*(support s m c).card*H/D ∧
      (w.length:ℝ) ≤ 16*(support s m c).card*H/D ∧
      support s m c ⊆ reduced s m A U r Δ F V w := by
  let X₀ := occupied s m c
  let Y := A.image Prod.fst
  let v := rowVector s m c
  let f := weight s m c
  let g : X W m → X W m → ℝ := RoughLocalized.entry m
  have hxY : X₀ ⊆ Y := image_subset_image hA
  have hv (x : X W m) (_ : x∈X₀) : ‖v x‖ ≤ H*f x := rowVector_norm s m hs c x hH.le hc
  have hpos (x : X W m) (_ : x∈X₀) : 0 ≤ f x := by unfold f weight; positivity
  have hnz (x : X W m) (hx : x∈X₀) (hu : x∉U) : 1 ≤ ‖v x‖ :=
    rowVector_lower s m (fun p => hp (.inl p))
      (fun p q h => hco (.inl p) (.inl q) (Sum.inl_injective.ne h)) hProper hx
      (fun he => hu (he.symm ▸ hU))
  have hN (x : X W m) (hx : x∈X₀) (hu : x∉U) :
      D/(4*H) ≤ ∑ y ∈ near X₀ r x, f y := by
    have h := near_mass X₀ U r g v f hr hH.le (by positivity : 0 ≤ 2/D) hE'
      (entry_self m) hpos hv hoff hnear hnz x hx hu
    apply (div_le_iff₀ (by positivity : 0 < 4*H)).mpr
    have hh := mul_le_mul_of_nonneg_left h hD.le
    field_simp at hh
    nlinarith only [hh]
  have henergy (a : X W m) (ha : a∈X₀) (hdis : Disjoint (component X₀ r a) U) :
      1 ≤ ∑ x ∈ component X₀ r a, ‖v x‖ * ‖corr g v (component X₀ r a) x‖ := by
    have hrow (x : X W m) (hx : x∈component X₀ r a) : x.1=a.1 := by
      have h := (mem_component.mp hx).2
      induction h with
      | refl => rfl
      | @tail y z hy hz ih =>
        have hz' := hz.2.2
        rw [hmetric] at hz'
        exact (row_eq_of_bound m hz' hL).symm.trans (ih (mem_component.mpr ⟨hz.1,hy⟩))
    exact component_energy s m c hProper hs hm hp hco _ ⟨a,mem_component.mpr ⟨ha,.refl⟩⟩
      (fun ho => Finset.disjoint_left.mp hdis ho hU) (fun x hx => (mem_component.mp hx).1) a.1 hrow
  have hLarge := component_large X₀ U r g v f hH.le hT hE hM.le he hpos hv hfar hnear henergy
  obtain ⟨S,hS,hdis,hSn,hcov,hfree⟩ := centre_cover (X := X₀) (Y := Y) (W := U) (R := r) hxY hr hpos
    (show 0 < D/(4*H) by positivity) hM hN hLarge
  have hRoots := @RoughForestAssembly.rooted_encoding (X W m) _ (Classical.decEq _) _ Y S U
    (by
      let _ : DecidableEq (X W m) := Classical.decEq _
      exact hS.trans (sdiff_subset.trans hxY))
    (5*r) Δ hΔ
  obtain ⟨F,hF,V,hV,w,hFn,hVn,hwn,hdec⟩ := hRoots
  have hsum : ∑ x ∈ X₀, f x = (support s m c).card := weight_sum s m c
  rw [hsum] at hSn hfree
  have hSn' : (S.card:ℝ) ≤ 4*(support s m c).card*H/D := by
    convert hSn using 1
    field_simp
  refine ⟨F,hF,V,hV,w,(by exact_mod_cast hFn : (F.card:ℝ) ≤ _).trans hfree,
    (by exact_mod_cast hVn : (V.card:ℝ) ≤ _).trans hSn',?_,?_⟩
  · have he₁ : (w.length:ℝ) ≤ 4*S.card := by exact_mod_cast hwn
    exact he₁.trans ((mul_le_mul_of_nonneg_left hSn' (by norm_num)).trans_eq (by ring))
  · intro z hz
    apply mem_filter.mpr
    refine ⟨hA hz,?_⟩
    have hh : z.1 ∈ window Y U S r := hcov (mem_image_of_mem Prod.fst hz)
    change z.1 ∈ window Y U (visited m r Δ F V w) r
    let _ : DecidableEq (X W m) := Classical.decEq _
    rcases mem_union.mp hh with h | h
    · exact mem_union_left _ h
    · obtain ⟨hx,x,hxS,hd⟩ := mem_region.mp h
      exact mem_union_right _ (mem_region.mpr ⟨hx,x,hdec hxS,hd⟩)

end
end Unity.RoughRecoveredForest
