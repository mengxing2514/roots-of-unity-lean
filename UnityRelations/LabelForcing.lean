module

public import UnityRelations.FiniteColour
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Counting colourings in which each edge sees every label

For a palette of size q, an edge missing a specified label has at most
(q-1)^s assignments on its s vertices. A real growth rate between
q-1 and q avoids the need to invoke a separate local lemma.
-/

namespace Unity.LabelForcing

open scoped Classical
open Finset
noncomputable section

variable {α : Type*} {q : ℕ}

def Full (c : α → Fin q) (e : Finset α) : Prop :=
  ∀ t : Fin q, ∃ a ∈ e, c a = t

def Good (E : Set (Finset α)) (S : Finset α) (c : α → Fin q) : Prop :=
  ∀ e ∈ E, e ⊆ S → Full c e

theorem good_congr {E : Set (Finset α)} {S : Finset α} {c f : α → Fin q}
    (hc : Good E S c) (heq : ∀ x ∈ S, f x = c x) : Good E S f := by
  intro e he hs t
  obtain ⟨a, ha, h⟩ := hc e he hs t
  exact ⟨a, ha, (heq a (hs ha)).trans h⟩

private theorem mem_assign {S : Finset α} {d : Fin q} {c : α → Fin q} :
    c ∈ Unity.FiniteColour.assignments d S ↔ ∀ x ∉ S, c x = d := by
  unfold Unity.FiniteColour.assignments
  constructor
  · intro hc x hx
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hc
    simp [hx]
  · intro hc
    refine Finset.mem_image.mpr ⟨fun x => c x.1, Finset.mem_univ _, ?_⟩
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hc x hx]

/-- Proper finite assignments, fixed to d outside the finite vertex set. -/
def good (E : Set (Finset α)) (d : Fin q) (S : Finset α) :
    Finset (α → Fin q) :=
  (Unity.FiniteColour.assignments d S).filter (Good E S)

private theorem mem_good {E : Set (Finset α)} {S : Finset α} {d : Fin q}
    {c : α → Fin q} :
    c ∈ good E d S ↔ (∀ x ∉ S, c x = d) ∧ Good E S c := by
  simp only [good, Finset.mem_filter, mem_assign]

private def extensions (E : Set (Finset α)) (d : Fin q) (S : Finset α) (v : α) :=
  (Unity.FiniteColour.assignments d S).filter (Good E (S.erase v))

private theorem extend_count (E : Set (Finset α)) (d : Fin q)
    (S : Finset α) {v : α} (hv : v ∈ S) :
    q * (good E d (S.erase v)).card ≤ (extensions E d S v).card := by
  let f : Fin q × (α → Fin q) → (α → Fin q) :=
    fun a x => if x = v then a.1 else a.2 x
  have hc : ((Finset.univ : Finset (Fin q)) ×ˢ good E d (S.erase v)).card =
      q * (good E d (S.erase v)).card := by simp
  rw [← hc]
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    obtain ⟨hout, hgood⟩ := mem_good.mp (Finset.mem_product.mp ha).2
    refine Finset.mem_filter.mpr ⟨mem_assign.mpr ?_, good_congr hgood ?_⟩
    · intro x hx
      have hxv : x ≠ v := by intro h; exact hx (h.symm ▸ hv)
      simp only [f, ite_eq_right hxv]
      exact hout x (fun h => hx (Finset.mem_erase.mp h).2)
    · intro x hx
      simp only [f, ite_eq_right (Finset.mem_erase.mp hx).1]
  · intro a ha b hb hab
    apply Prod.ext
    · simpa [f] using congrFun hab v
    · funext x
      by_cases hx : x = v
      · subst x
        have ha' := (mem_good.mp (Finset.mem_product.mp ha).2).1 v (Finset.notMem_erase _ _)
        have hb' := (mem_good.mp (Finset.mem_product.mp hb).2).1 v (Finset.notMem_erase _ _)
        exact ha'.trans hb'.symm
      · simpa [f, hx] using congrFun hab x

/-- Edges inside S through the just-added vertex. -/
def incident (E : Set (Finset α)) (S : Finset α) (v : α) : Finset (Finset α) :=
  S.powerset.filter fun e => e ∈ E ∧ v ∈ e

private def bad (E : Set (Finset α)) (d : Fin q) (S : Finset α) (v : α)
    (e : Finset α) (t : Fin q) : Finset (α → Fin q) :=
  (extensions E d S v).filter fun c => ∀ x ∈ e, c x ≠ t

private theorem card_fin_ne (t : Fin q) :
    Fintype.card {w : Fin q // w ≠ t} = q - 1 := by
  have he : Fintype.card {w : Fin q // w = t} = 1 := by
    have : Unique {w : Fin q // w = t} :=
      { default := ⟨t, rfl⟩, uniq := fun a => Subtype.ext a.2 }
    exact @Fintype.card_unique _ this _
  have h := Fintype.card_subtype_compl (fun w : Fin q => w = t)
  rw [he, Fintype.card_fin] at h
  exact h

/-- Delete the entire edge; its surviving data consist of a colouring of the
complement and a colouring of the deleted edge omitting the nominated label. -/
private theorem bad_injection (E : Set (Finset α)) (d : Fin q) (S e : Finset α)
    {v : α} (hv : v ∈ e) (t : Fin q) :
    (bad E d S v e t).card ≤ (good E d (S \ e)).card * (q - 1) ^ e.card := by
  let trim (c : α → Fin q) : α → Fin q := fun x => if x ∈ e then d else c x
  have hsub : S \ e ⊆ S.erase v := by
    intro x hx
    obtain ⟨hxS, hxe⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hxe (h.symm ▸ hv), hxS⟩
  have htrim (c : ↥(bad E d S v e t)) : trim c.1 ∈ good E d (S \ e) := by
    obtain ⟨hc, _⟩ := Finset.mem_filter.mp c.2
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hc
    refine mem_good.mpr ⟨?_, good_congr (fun b hb hs => hp b hb (hs.trans hsub)) ?_⟩
    · intro x hx
      by_cases hxe : x ∈ e
      · simp [trim, hxe]
      · simp only [trim, ite_eq_right hxe]
        exact mem_assign.mp ha x (fun hxS => hx (Finset.mem_sdiff.mpr ⟨hxS, hxe⟩))
    · intro x hx
      simp [trim, (Finset.mem_sdiff.mp hx).2]
  let f : ↥(bad E d S v e t) →
      ↥(good E d (S \ e)) × (↥e → {a : Fin q // a ≠ t}) :=
    fun c => (⟨trim c.1, htrim c⟩,
      fun x => ⟨c.1 x.1, (Finset.mem_filter.mp c.2).2 x.1 x.2⟩)
  have hf : Function.Injective f := by
    intro c a h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ e
    · exact congrArg (fun z => ((z.2 ⟨x, hx⟩).1 : Fin q)) h
    · have h' := congrArg (fun z => ((z.1).1 x : Fin q)) h
      simpa [f, trim, hx] using h'
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_fun, card_fin_ne] using hc

private theorem extension_cover (E : Set (Finset α)) (d : Fin q) (S : Finset α)
    (v : α) : (extensions E d S v).card ≤
      (good E d S).card + ∑ e ∈ incident E S v, ∑ t : Fin q, (bad E d S v e t).card := by
  let bads := fun e => Finset.univ.biUnion (bad E d S v e)
  have hsub : extensions E d S v ⊆ good E d S ∪ (incident E S v).biUnion bads := by
    intro c hc
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hc
    by_cases h : Good E S c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · unfold Good Full at h
      push Not at h
      obtain ⟨e, he, hes, t, ht⟩ := h
      have hv : v ∈ e := by
        by_contra hv'
        obtain ⟨a, ha', ht'⟩ := hp e he (Finset.subset_erase.mpr ⟨hes, hv'⟩) t
        exact ht a ha' ht'
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hes, he, hv⟩,
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hc, ht⟩⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro e _
  exact Finset.card_biUnion_le

/-- A finite aggregate budget. The number q can later be twice the desired
palette size, or one can keep q and choose a real growth rate close to q. -/
def Budget (E : Set (Finset α)) (q : ℕ) (r : ℝ) : Prop :=
  ∀ S : Finset α, ∀ v ∈ S,
    (∑ e ∈ incident E S v,
      (q : ℝ) * ((q - 1 : ℕ) : ℝ) ^ e.card / r ^ (e.card - 1)) ≤ q - r

private theorem iterate_growth {E : Set (Finset α)} {r : ℝ} {d : Fin q}
    {S : Finset α} (hr : 0 < r)
    (ih : ∀ T ⊂ S, ∀ v ∈ T,
      r * ((good E d (T.erase v)).card : ℝ) ≤ (good E d T).card)
    {T D : Finset α} (hT : T ⊂ S) (hD : D ⊆ T) :
    r ^ (T.card - D.card) * ((good E d D).card : ℝ) ≤ (good E d T).card := by
  induction T using Finset.strongInductionOn with
  | _ T step =>
    by_cases he : D = T
    · subst D
      simp
    have hlt : D ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hD, he⟩
    obtain ⟨v, hv, hvD⟩ := (Finset.ssubset_iff_of_subset hD).mp hlt
    have hev := Finset.erase_ssubset hv
    have hes : T.erase v ⊂ S :=
      ⟨hev.1.trans hT.1, fun hs => hT.2 (hs.trans hev.1)⟩
    have hstep := step _ hev hes (Finset.subset_erase.mpr ⟨hD, hvD⟩)
    have nh := Finset.card_lt_card hlt
    have hcard : T.card - D.card = ((T.erase v).card - D.card) + 1 := by
      rw [Finset.card_erase_of_mem hv]
      omega
    rw [hcard, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep hr.le).trans (ih T hT v hv)

/-- Actual growth for every finite vertex set. -/
theorem extension_bound (E : Set (Finset α)) {r : ℝ} (hr : 0 < r)
    (hb : Budget E q r) (d : Fin q) (S : Finset α) :
    ∀ v ∈ S, r * ((good E d (S.erase v)).card : ℝ) ≤ (good E d S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v hv
    let Z : ℝ := (good E d (S.erase v)).card
    have Zpos : 0 ≤ Z := by
      unfold Z
      exact Nat.cast_nonneg _
    have hcount := (extend_count E d S hv).trans (extension_cover E d S v)
    have hc : (q : ℝ) * Z ≤ ((good E d S).card : ℝ) +
        ∑ e ∈ incident E S v, ∑ t : Fin q, ((bad E d S v e t).card : ℝ) := by
      unfold Z
      exact_mod_cast hcount
    have he (e : Finset α) (hm : e ∈ incident E S v) :
        ∀ t, ((bad E d S v e t).card : ℝ) ≤
          (((q - 1 : ℕ) : ℝ) ^ e.card / r ^ (e.card - 1)) * Z := by
      obtain ⟨hes, _, hve⟩ := Finset.mem_filter.mp hm
      have hes' := Finset.mem_powerset.mp hes
      have hsub : S \ e ⊆ S.erase v := by
        intro x hx
        obtain ⟨hxS, hxe⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hxe (h.symm ▸ hve), hxS⟩
      have hd : (S.erase v).card - (S \ e).card = e.card - 1 := by
        have hl := Finset.card_le_card hes'
        have he0 : 0 < e.card := Finset.card_pos.mpr ⟨v, hve⟩
        rw [Finset.card_erase_of_mem hv, Finset.card_sdiff_of_subset hes']
        omega
      have hgr := iterate_growth hr ih (Finset.erase_ssubset hv) hsub
      rw [hd] at hgr
      intro t
      have hbad := bad_injection E d S e hve t
      have hbad' : ((bad E d S v e t).card : ℝ) ≤
          ((q - 1 : ℕ) : ℝ)^e.card * ((good E d (S \ e)).card : ℝ) := by
        exact_mod_cast (show _ ≤ (q - 1)^e.card * (good E d (S \ e)).card by
          rw [mul_comm]; exact hbad)
      have hn : 0 < r ^ (e.card - 1) := pow_pos hr _
      calc
        _ ≤ _ := hbad'
        _ = (((q - 1 : ℕ) : ℝ) ^ e.card / r ^ (e.card - 1)) *
             (r ^ (e.card - 1) * ((good E d (S \ e)).card : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hgr (by positivity)
    have hsum : (∑ e ∈ incident E S v, ∑ t : Fin q, ((bad E d S v e t).card : ℝ)) ≤
        (∑ e ∈ incident E S v,
          (q : ℝ) * ((q - 1 : ℕ) : ℝ)^e.card / r^(e.card - 1)) * Z := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e hm
      calc
        _ ≤ ∑ _t : Fin q, ((((q - 1 : ℕ) : ℝ)^e.card / r^(e.card - 1)) * Z) :=
          Finset.sum_le_sum fun t _ => he e hm t
        _ = _ := by simp [mul_div_assoc, mul_assoc]
    have hmoney := hsum.trans (mul_le_mul_of_nonneg_right (hb S v hv) Zpos)
    change r * Z ≤ ((good E d S).card : ℝ)
    nlinarith only [hc, hmoney]

theorem finite_labels (E : Set (Finset α)) (hq : 0 < q) {r : ℝ} (hr : 0 < r)
    (hsize : ∀ e ∈ E, e.Nonempty) (hb : Budget E q r) (S : Finset α) :
    ∃ c : α → Fin q, Good E S c := by
  let d : Fin q := ⟨0, hq⟩
  have hp : 0 < (good E d S).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨v, hv⟩ := hS
        have hpos : 0 < ((good E d (S.erase v)).card : ℝ) := by
          exact_mod_cast (ih _ (Finset.erase_ssubset hv))
        have hprev := (mul_pos hr hpos).trans_le (extension_bound E hr hb d S v hv)
        exact_mod_cast hprev
      · have hS' := Finset.not_nonempty_iff_eq_empty.mp hS
        subst S
        apply Finset.card_pos.mpr
        refine ⟨fun _ => d, mem_good.mpr ⟨fun _ _ => rfl, ?_⟩⟩
        intro e he hs
        obtain ⟨a, ha⟩ := hsize e he
        simpa using hs ha
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
  exact ⟨c, (mem_good.mp hc).2⟩

/-- Compactness turns the same finite budget into one labelling of the
whole vertex set with every label on every edge. -/
theorem exists_labels (E : Set (Finset α)) (hq : 0 < q) {r : ℝ} (hr : 0 < r)
    (hsize : ∀ e ∈ E, e.Nonempty) (hb : Budget E q r) :
    ∃ c : α → Fin q, ∀ e ∈ E, Full c e := by
  let K := fun S : Finset α => {c : α → Fin q | Good E S c}
  have hdir : Directed (· ⊇ ·) K := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro c hc e he hes
      exact hc e he (hes.trans Finset.subset_union_left)
    · intro c hc e he het
      exact hc e he (het.trans Finset.subset_union_right)
  have hne : ∀ S, (K S).Nonempty := fun S => finite_labels E hq hr hsize hb S
  have hcl (S : Finset α) : IsClosed (K S) := by
    let proj : (α → Fin q) → (↥S → Fin q) := fun c x => c x.1
    have hcont : Continuous proj := continuous_pi fun x => continuous_apply x.1
    have heq : K S = proj ⁻¹' (proj '' K S) := by
      ext c
      constructor
      · exact fun hc => ⟨c, hc, rfl⟩
      · rintro ⟨f, hf, hfc⟩
        exact good_congr (show Good E S f from hf)
          (fun x hx => (congrFun hfc ⟨x, hx⟩).symm)
    rw [heq]
    exact (isClosed_discrete _).preimage hcont
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hne (fun S => (hcl S).isCompact) hcl
  refine ⟨c, fun e he => ?_⟩
  have h : Good E e c := Set.mem_iInter.mp hc e
  exact h e he (Finset.Subset.refl e)

end
end Unity.LabelForcing
