module

public import UnityRelations.RelationAxes
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Pi
public import Lean.Elab.Tactic.Omega

@[expose] public section
open Finset
open scoped BigOperators
namespace RootRado

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

private def remove (A : ι → Finset β) (i : ι) (x : β) : ι → Finset β :=
  fun j => if j = i then (A j).erase x else A j

private theorem remove_sub (A : ι → Finset β) (i : ι) (x : β) (j : ι) :
    remove A i x j ⊆ A j := by
  by_cases h : j = i
  · simpa [remove, h] using (erase_subset x (A i))
  · simp [remove, h]

private theorem can_remove (r : Finset β → ℤ)
    (mono : ∀ {X Y : Finset β}, X ⊆ Y → r X ≤ r Y)
    (submod : ∀ X Y : Finset β, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (A : ι → Finset β) (admissible : ∀ J : Finset ι, (J.card : ℤ) ≤ r (J.biUnion A))
    {i : ι} {x y : β} (hxy : x ≠ y) :
    (∀ J : Finset ι, (J.card : ℤ) ≤ r (J.biUnion (remove A i x))) ∨
    (∀ K : Finset ι, (K.card : ℤ) ≤ r (K.biUnion (remove A i y))) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩ := h
  have hiJ : i ∈ J := by
    by_contra hi
    have hEq : J.biUnion (remove A i x) = J.biUnion A := by
      ext z
      simp only [mem_biUnion, remove]
      exact exists_congr fun j => and_congr_right fun hj => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hj hi)]
    exact (not_lt_of_ge (admissible J)) (hEq ▸ hJ)
  have hiK : i ∈ K := by
    by_contra hi
    have hEq : K.biUnion (remove A i y) = K.biUnion A := by
      ext z
      simp only [mem_biUnion, remove]
      exact exists_congr fun j => and_congr_right fun hj => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hj hi)]
    exact (not_lt_of_ge (admissible K)) (hEq ▸ hK)
  let X := J.biUnion (remove A i x)
  let Y := K.biUnion (remove A i y)
  have hunion : (J ∪ K).biUnion A ⊆ X ∪ Y := by
    intro z hz
    obtain ⟨j,hj,hzA⟩ := mem_biUnion.mp hz
    by_cases hji : j = i
    · subst j
      by_cases hx : z = x
      · apply mem_union_right
        exact mem_biUnion.mpr ⟨i, hiK, by simpa [remove, hx, hxy] using hzA⟩
      · apply mem_union_left
        exact mem_biUnion.mpr ⟨i, hiJ, by simp [remove, hx, hzA]⟩
    · rcases mem_union.mp hj with h1 | h2
      · exact mem_union_left _ (mem_biUnion.mpr ⟨j,h1,by simpa [remove,hji] using hzA⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,h2,by simpa [remove,hji] using hzA⟩)
  have hinter : ((J ∩ K).erase i).biUnion A ⊆ X ∩ Y := by
    intro z hz
    obtain ⟨j,hj,hzA⟩ := mem_biUnion.mp hz
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨h1,h2⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,h1,by simpa [remove,hji] using hzA⟩,
      mem_biUnion.mpr ⟨j,h2,by simpa [remove,hji] using hzA⟩⟩
  have hu := (admissible (J ∪ K)).trans (mono hunion)
  have ht := (admissible ((J ∩ K).erase i)).trans (mono hinter)
  have huCard := card_union_add_card_inter J K
  have hnCard := card_erase_add_one (mem_inter.mpr ⟨hiJ,hiK⟩)
  have hb := submod X Y
  change r X < (J.card : ℤ) at hJ
  change r Y < (K.card : ℤ) at hK
  omega

variable [Fintype ι]

theorem rado (r : Finset β → ℤ)
    (mono : ∀ {X Y : Finset β}, X ⊆ Y → r X ≤ r Y)
    (submod : ∀ X Y : Finset β, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (rankCard : ∀ X : Finset β, r X ≤ X.card)
    (A : ι → Finset β) (admissible : ∀ J : Finset ι, (J.card : ℤ) ≤ r (J.biUnion A)) :
    ∃ a : ι → β, (∀ i, a i ∈ A i) ∧ r (univ.image a) = Fintype.card ι := by
  classical
  let m (B : ι → Finset β) := ∑ i, (B i).card
  have all : ∀ n : ℕ, ∀ B : ι → Finset β, m B = n →
      (∀ J : Finset ι, (J.card : ℤ) ≤ r (J.biUnion B)) →
      ∃ b : ι → β, (∀ i, b i ∈ B i) ∧ r (univ.image b) = Fintype.card ι := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hn hB
      have hnon (i : ι) : (B i).Nonempty := by
        have hb := hB {i}
        simp only [card_singleton, singleton_biUnion] at hb
        have hr := rankCard (B i)
        apply Finset.card_pos.mp
        omega
      by_cases htwo : ∃ (i : ι) (x y : β), x ∈ B i ∧ y ∈ B i ∧ x ≠ y
      · obtain ⟨i,x,y,hx,hy,hxy⟩ := htwo
        have take {z : β} (hz : z ∈ B i)
            (hB' : ∀ J : Finset ι, (J.card : ℤ) ≤ r (J.biUnion (remove B i z))) :
            ∃ b : ι → β, (∀ j, b j ∈ B j) ∧ r (univ.image b) = Fintype.card ι := by
          have hless : m (remove B i z) < m B := by
            unfold m
            apply sum_lt_sum
            · intro j _
              exact card_le_card (remove_sub B i z j)
            · refine ⟨i,mem_univ _,?_⟩
              simpa [remove] using card_erase_lt_of_mem hz
          obtain ⟨b,hb,hr⟩ := ih _ (hn ▸ hless) _ rfl hB'
          exact ⟨b, fun j => remove_sub B i z j (hb j), hr⟩
        exact (can_remove r mono submod B hB hxy).elim (take hx) (take hy)
      · choose b hb using hnon
        have hu : univ.image b = univ.biUnion B := by
          ext z
          constructor
          · rintro hz
            obtain ⟨i,_,rfl⟩ := mem_image.mp hz
            exact mem_biUnion.mpr ⟨i,mem_univ _,hb i⟩
          · rintro hz
            obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
            have he : b i = z := by
              by_contra hd
              exact htwo ⟨i,b i,z,hb i,hi,hd⟩
            exact mem_image.mpr ⟨i,mem_univ _,he⟩
        refine ⟨b,hb,le_antisymm ?_ ?_⟩
        · exact (rankCard _).trans (by exact_mod_cast (card_image_le (s := (univ : Finset ι)) (f := b)).trans_eq card_univ)
        · rw [hu, ← card_univ]
          exact hB univ
  exact all _ A rfl admissible

section Vector

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [DecidableEq V]

/-- The rank of a finite set of vectors. -/
noncomputable def vectorRank (X : Finset V) : ℤ :=
  Module.finrank K (Submodule.span K (↑X : Set V))

omit [DecidableEq V] in
theorem vectorRank_mono {X Y : Finset V} (h : X ⊆ Y) :
    vectorRank (K := K) X ≤ vectorRank (K := K) Y := by
  unfold vectorRank
  exact_mod_cast Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr h))

omit [DecidableEq V] in
theorem vectorRank_card (X : Finset V) : vectorRank (K := K) X ≤ X.card := by
  unfold vectorRank
  exact_mod_cast (by simpa using (finrank_span_le_card (R := K) (↑X : Set V)))

theorem vectorRank_submod (X Y : Finset V) :
    vectorRank (K := K) (X ∪ Y) + vectorRank (K := K) (X ∩ Y) ≤
    vectorRank (K := K) X + vectorRank (K := K) Y := by
  unfold vectorRank
  rw [Finset.coe_union, Submodule.span_union]
  have hi : Submodule.span K (↑(X ∩ Y) : Set V) ≤
      Submodule.span K (↑X : Set V) ⊓ Submodule.span K (↑Y : Set V) := by
    refine le_inf (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · exact Finset.coe_subset.mpr inter_subset_left
    · exact Finset.coe_subset.mpr inter_subset_right
  have hdim := Submodule.finrank_mono hi
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (↑X : Set V)) (Submodule.span K (↑Y : Set V))
  omega

/-- Rado's selection theorem for vector spaces, using the finite-set rank
inequality on every collection of indices. -/
theorem vector_rado (A : ι → Finset V)
    (h : ∀ J : Finset ι, J.card ≤ Module.finrank K (Submodule.span K (↑(J.biUnion A) : Set V))) :
    ∃ b : ι → V, (∀ i, b i ∈ A i) ∧ LinearIndependent K b := by
  obtain ⟨b,hb,hr⟩ := rado (vectorRank (K := K)) vectorRank_mono
    vectorRank_submod vectorRank_card A (fun J => by unfold vectorRank; exact_mod_cast h J)
  refine ⟨b,hb,linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  unfold vectorRank at hr
  rw [coe_image, coe_univ, Set.image_univ] at hr
  exact_mod_cast hr.symm

end Vector

section Coloured

variable {κ K : Type*} [Fintype κ] [DecidableEq κ] [DivisionRing K]
  {W : κ → Type*} [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)]


/-- Pick a color for each index so that each selected family of vectors is
independent. The target spaces may depend on the color. -/
theorem colored_rado (v : ∀ c, ι → W c)
    (h : ∀ J : Finset ι, J.card ≤ ∑ c, Module.finrank K
      (Submodule.span K ((v c) '' (↑J : Set ι)))) :
    ∃ color : ι → κ, ∀ c, LinearIndependent K
      (fun j : {j // color j = c} => v c j.val) := by
  classical
  let f (j : ι) (c : κ) : (c : κ) → W c := Pi.single c (v c j)
  let A (j : ι) := univ.image (f j)
  have hA (J : Finset ι) : J.card ≤
      Module.finrank K (Submodule.span K (↑(J.biUnion A) : Set ((c : κ) → W c))) := by
    let P := Submodule.span K (↑(J.biUnion A) : Set ((c : κ) → W c))
    let S (c : κ) := Submodule.span K ((v c) '' (↑J : Set ι))
    have hs (c : κ) (w : S c) : Pi.single c (w : W c) ∈ P := by
      have hm : S c ≤ P.comap (LinearMap.single K W c) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        change f j c ∈ P
        exact Submodule.subset_span (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨c,mem_univ _,rfl⟩⟩)
      exact hm w.property
    have hp (x : (c : κ) → S c) : (fun c => (x c : W c)) ∈ P := by
      rw [← LinearMap.sum_single_apply (φ := W) (fun c => (x c : W c))]
      exact Submodule.sum_mem P fun c _ => hs c (x c)
    let e : ((c : κ) → S c) →ₗ[K] P :=
      { toFun := fun x => ⟨fun c => (x c : W c),hp x⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    have he : Function.Injective e := by
      intro x y hxy
      funext c
      exact Subtype.ext (congrFun (congrArg Subtype.val hxy) c)
    let _ : Module.Finite K P := inferInstanceAs (Module.Finite K (Submodule.span K (↑(J.biUnion A) : Set ((c : κ) → W c))))
    let _ (c : κ) : Module.Finite K (S c) :=
      Module.Finite.span_of_finite K (J.finite_toSet.image (v c))
    have hdim := LinearMap.finrank_le_finrank_of_injective he
    rw [Module.finrank_pi_fintype] at hdim
    exact (h J).trans hdim
  obtain ⟨b,hb,hind⟩ := vector_rado (K := K) A hA
  have hchoose (j : ι) : ∃ c, f j c = b j := by
    obtain ⟨c,_,hc⟩ := mem_image.mp (hb j)
    exact ⟨c,hc⟩
  choose color hcolor using hchoose
  refine ⟨color,fun c => ?_⟩
  apply LinearIndependent.of_comp (LinearMap.single K W c)
  have hsub := hind.comp (fun (j : {j // color j = c}) => j.val) Subtype.val_injective
  convert hsub using 1
  funext j
  show Pi.single c (v c j.val) = b j.val
  rw [← hcolor j.val]
  change Pi.single c (v c j.val) = Pi.single (color j.val) (v (color j.val) j.val)
  rw [j.property]

end Coloured

/-- Edmonds' rank-count criterion for a partition into at most q
independent classes of a finite family of vectors. -/
theorem vector_partition {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (q : ℕ) (v : ι → V)
    (h : ∀ J : Finset ι, J.card ≤ q * Module.finrank K
      (Submodule.span K (v '' (↑J : Set ι)))) :
    ∃ color : ι → Fin q, ∀ c, LinearIndependent K
      (fun j : {j // color j = c} => v j.val) := by
  apply colored_rado (κ := Fin q) (W := fun _ => V) (fun _ => v)
  intro J
  simpa using h J

section Average

variable {K V τ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype τ]

omit [Fintype ι] in
/-- Averaging any finite family of independent subfamilies gives a rank lower
bound from the minimum number of occurrences of each index. -/
theorem incidence_rank (v : ι → V) (B : τ → Finset ι)
    (indep : ∀ t, LinearIndependent K (fun j : (B t : Set ι) => v j.val))
    (L : ℕ) (cover : ∀ j, L ≤ (univ.filter fun t => j ∈ B t).card) (J : Finset ι) :
    J.card * L ≤ Fintype.card τ * Module.finrank K
      (Submodule.span K (v '' (↑J : Set ι))) := by
  classical
  let P := Submodule.span K (v '' (↑J : Set ι))
  have hr (t : τ) : (J ∩ B t).card ≤ Module.finrank K P := by
    let I := J ∩ B t
    let into : ↥(I : Set ι) → ↥(B t : Set ι) :=
      fun x => ⟨x.val, (mem_inter.mp x.property).2⟩
    have hi : Function.Injective into := fun x y h => Subtype.ext (congrArg (fun z : ↥(B t : Set ι) => z.val) h)
    have hli : LinearIndependent K (fun x : (I : Set ι) => v x.val) :=
      (indep t).comp into hi
    have he := finrank_span_eq_card hli
    have hsp : Submodule.span K (Set.range (fun x : (I : Set ι) => v x.val)) ≤ P := by
      apply Submodule.span_mono
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val, (mem_inter.mp x.property).1, rfl⟩
    let _ : Module.Finite K P := Module.Finite.span_of_finite K (J.finite_toSet.image v)
    have hm := Submodule.finrank_mono hsp
    rw [he] at hm
    rw [Fintype.card_of_finset' I (fun _ => Iff.rfl)] at hm
    exact hm
  calc
    J.card * L = ∑ j ∈ J, L := by simp
    _ ≤ ∑ j ∈ J, (univ.filter fun t => j ∈ B t).card :=
      sum_le_sum fun j _ => cover j
    _ = ∑ j ∈ J, ∑ t : τ, if j ∈ B t then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ t : τ, ∑ j ∈ J, if j ∈ B t then 1 else 0 := Finset.sum_comm
    _ = ∑ t : τ, (J ∩ B t).card := by
      apply sum_congr rfl
      intro t _
      simp only [Finset.sum_boole, Nat.cast_id]
      have hEq : J.filter (fun j => j ∈ B t) = J ∩ B t := by ext j; simp
      rw [hEq]
    _ ≤ ∑ _ : τ, Module.finrank K P := sum_le_sum fun t _ => hr t
    _ = _ := by simp [P]

/-- Every index occurring in at least L independent subfamilies among T
admits a coloring with q independent classes if T≤qL. -/
theorem vector_partition_of_incidence (v : ι → V) (B : τ → Finset ι)
    (indep : ∀ t, LinearIndependent K (fun j : (B t : Set ι) => v j.val))
    (L q : ℕ) (hL : 0 < L) (cover : ∀ j, L ≤ (univ.filter fun t => j ∈ B t).card)
    (hcount : Fintype.card τ ≤ q * L) :
    ∃ color : ι → Fin q, ∀ c, LinearIndependent K
      (fun j : {j // color j = c} => v j.val) := by
  classical
  apply vector_partition q v
  intro J
  apply Nat.le_of_mul_le_mul_right (c := L) _ hL
  calc
    J.card * L ≤ Fintype.card τ * Module.finrank K
        (Submodule.span K (v '' (↑J : Set ι))) := incidence_rank v B indep L cover J
    _ ≤ (q * L) * Module.finrank K
        (Submodule.span K (v '' (↑J : Set ι))) := Nat.mul_le_mul_right _ hcount
    _ = _ := by ac_rfl

end Average

section Translate

variable [AddCommGroup ι] {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Translate a finite index family in a finite additive group. -/
def translate (B : Finset ι) (g : ι) : Finset ι := B.image (g + ·)

theorem card_translate_occurrences (B : Finset ι) (x : ι) :
    (univ.filter fun g => x ∈ translate B g).card = B.card := by
  classical
  refine card_bij (fun g _ => x - g) ?_ ?_ ?_
  · intro g hg
    obtain ⟨y,hy,hxy⟩ := mem_image.mp (mem_filter.mp hg).2
    have he : x - g = y := by rw [← hxy, add_comm, add_sub_cancel_right]
    rwa [he]
  · intro g hg h hh e
    exact (Equiv.subLeft x).injective e
  · intro y hy
    refine ⟨x-y,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨y,hy,sub_add_cancel _ _⟩⟩,?_⟩
    simp

/-- Average the translates of one independent set, then apply Edmonds'
rank criterion at the integer palette size q. -/
theorem partition_of_translated_basis (v : ι → V) (B : Finset ι)
    (hn : B.Nonempty) (q : ℕ)
    (hsize : Fintype.card ι ≤ q * B.card)
    (hshift : ∀ g, LinearIndependent K (fun j : (translate B g : Set ι) => v j.val)) :
    ∃ color : ι → Fin q, ∀ c, LinearIndependent K
      (fun j : {j // color j = c} => v j.val) := by
  apply vector_partition_of_incidence v (translate B) hshift B.card q
      (Finset.card_pos.mpr hn) _ hsize
  intro x
  exact (card_translate_occurrences B x).ge

end Translate

end RootRado






namespace Unity.PrimePalette
open Finset CyclotomicBox
open scoped Classical
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

theorem partition (hprime : ∀ p, (n p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1)) (q : ℕ)
    (hc : CyclotomicRank.order n ≤ q * (CyclotomicRank.order n).totient) :
    ∃ color : Digits n → Fin q, ∀ c, LinearIndependent ℚ
      (fun d : {d // color d = c} => PrimeCycle.value n d.val) := by
  let B : Finset (Digits n) := univ.image (short n)
  have hinj : Function.Injective (short n) := by
    intro x y h
    funext p
    exact Fin.succ_injective _ (congrFun h p)
  have hn (p : P) : 0 < n p := by
    have := (hprime p).two_le
    omega
  have hB : B.Nonempty := by
    let b : BasisDigits n := fun p => ⟨0,hn p⟩
    exact ⟨short n b,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩
  have hsz : Fintype.card (Digits n) ≤ q * B.card := by
    rw [← CyclotomicRank.order_eq_card n, show B.card = Fintype.card (BasisDigits n) from
      (Finset.card_image_of_injective _ hinj).trans card_univ,
      ← CyclotomicRank.totient_order n hprime hco]
    exact hc
  apply RootRado.partition_of_translated_basis (PrimeCycle.value n) B hB q hsz
  intro g
  let T := RootRado.translate B g
  have hm (x : ↥(T : Set (Digits n))) : ∃ b : BasisDigits n, g + short n b = x.val := by
    obtain ⟨y,hy,hxy⟩ := mem_image.mp x.property
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact ⟨b,hxy⟩
  choose b hb using hm
  have hbi : Function.Injective b := by
    intro x y h
    exact Subtype.ext ((hb x).symm.trans ((congrArg (fun d => g + short n d) h).trans (hb y)))
  have hli := (CyclotomicRank.short_independent n hprime hco).comp b hbi
  let f : ℂ →ₗ[ℚ] ℂ := LinearMap.mulLeft ℚ (PrimeCycle.value n g)
  have hf : Function.Injective f := mul_right_injective₀ (PrimeCycle.root n g).property.ne_zero
  have h := hli.map' f (LinearMap.ker_eq_bot.mpr hf)
  convert h using 1
  funext x
  change PrimeCycle.value n x.val =
    PrimeCycle.value n g * PrimeCycle.value n (short n (b x))
  rw [← RelationAxes.value_add n, hb]

end
end Unity.PrimePalette
