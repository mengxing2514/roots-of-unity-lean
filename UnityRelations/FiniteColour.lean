module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A colouring criterion for hypergraphs of unbounded rank

A vertex belongs to at most A^(j-1) edges of size j, for each j at least two.
The finite argument counts extensions of a proper colouring. Compactness of the
product of finite palettes then gives one colouring of the entire vertex set.
-/

namespace Unity.FiniteColour

open scoped Classical
noncomputable section

variable {α : Type*} {q : ℕ}

/-- The incidence bound refers to the actual set of edges, without multiplicity. -/
def DegreeBound (E : Set (Finset α)) (A : ℕ) : Prop :=
  ∀ (v : α) (j : ℕ), 2 ≤ j →
    {e : Finset α | e ∈ E ∧ v ∈ e ∧ e.card = j}.Finite ∧
    {e : Finset α | e ∈ E ∧ v ∈ e ∧ e.card = j}.ncard ≤ A ^ (j - 1)

def Mono (c : α → Fin q) (e : Finset α) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, c x = c y

/-- Only edges contained in S impose constraints. -/
def Proper (E : Set (Finset α)) (S : Finset α) (c : α → Fin q) : Prop :=
  ∀ e ∈ E, e ⊆ S → ¬Mono c e

private theorem proper_congr {E : Set (Finset α)} {S : Finset α} {c f : α → Fin q}
    (hc : Proper E S c) (h : ∀ x ∈ S, f x = c x) : Proper E S f := by
  intro e he hsub hm
  apply hc e he hsub
  intro x hx y hy
  rw [← h x (hsub hx), ← h y (hsub hy)]
  exact hm x hx y hy

/-- Exactly one representative per colouring of S, extending it by d outside S. -/
def assignments (d : Fin q) (S : Finset α) : Finset (α → Fin q) :=
  Finset.univ.image fun f : (↥S → Fin q) =>
    fun x => if h : x ∈ S then f ⟨x, h⟩ else d

private theorem mem_assignments {S : Finset α} {d : Fin q} {c : α → Fin q} :
    c ∈ assignments d S ↔ ∀ x ∉ S, c x = d := by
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

def good (E : Set (Finset α)) (d : Fin q) (S : Finset α) : Finset (α → Fin q) :=
  (assignments d S).filter (Proper E S)

private theorem mem_good {E : Set (Finset α)} {S : Finset α} {d : Fin q} {c : α → Fin q} :
    c ∈ good E d S ↔ (∀ x ∉ S, c x = d) ∧ Proper E S c := by
  simp only [good, Finset.mem_filter, mem_assignments]

/-- Colourings obtained by adding a colour at v, before imposing edges through v. -/
private def extensions (E : Set (Finset α)) (d : Fin q) (S : Finset α) (v : α) :=
  (assignments d S).filter (Proper E (S.erase v))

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
    refine Finset.mem_filter.mpr ⟨mem_assignments.mpr ?_, proper_congr hgood ?_⟩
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

private def incident (E : Set (Finset α)) (S : Finset α) (v : α) (i : ℕ) :=
  S.powerset.filter fun e => e ∈ E ∧ v ∈ e ∧ e.card = i + 2

private theorem incident_card {E : Set (Finset α)} {A : ℕ} (hdeg : DegreeBound E A)
    (S : Finset α) (v : α) (i : ℕ) :
    (incident E S v i).card ≤ A ^ (i + 1) := by
  obtain ⟨hfin, hcard⟩ := hdeg v (i + 2) (by omega)
  rw [← Set.ncard_coe_finset]
  have hsub : (incident E S v i : Set (Finset α)) ⊆
      {e : Finset α | e ∈ E ∧ v ∈ e ∧ e.card = i + 2} :=
    fun _ he => (Finset.mem_filter.mp he).2
  exact (Set.ncard_le_ncard hsub hfin).trans (by simpa using hcard)

private def bad (E : Set (Finset α)) (d : Fin q) (S : Finset α) (v : α) (e : Finset α) :=
  (extensions E d S v).filter fun c => Mono c e

/-- Retaining one vertex w of a monochromatic edge determines the colours
at all its deleted vertices. -/
private theorem bad_injection (E : Set (Finset α)) (d : Fin q) (S e : Finset α)
    {v w : α} (hv : v ∈ e) (hw : w ∈ e) (hne : w ≠ v) :
    (bad E d S v e).card ≤ (good E d (S \ e.erase w)).card := by
  let D := S \ e.erase w
  let f : (α → Fin q) → (α → Fin q) :=
    fun c x => if x ∈ e.erase w then d else c x
  have hsub : D ⊆ S.erase v := by
    intro x hx
    obtain ⟨hxS, hx'⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hxS⟩
    intro heq
    subst x
    exact hx' (Finset.mem_erase.mpr ⟨hne.symm, hv⟩)
  apply Finset.card_le_card_of_injOn f
  · intro c hc
    obtain ⟨hc', _⟩ := Finset.mem_filter.mp hc
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hc'
    refine mem_good.mpr ⟨?_, ?_⟩
    · intro x hx
      by_cases hxe : x ∈ e.erase w
      · simp only [f, ite_eq_left hxe]
      · simp only [f, ite_eq_right hxe]
        exact mem_assignments.mp ha x (fun h => hx (Finset.mem_sdiff.mpr ⟨h, hxe⟩))
    · have hcD : Proper E D c := fun a ha' h => hp a ha' (h.trans hsub)
      apply proper_congr hcD
      intro x hx
      simp only [f, ite_eq_right (Finset.mem_sdiff.mp hx).2]
  · intro c hc g hg hfg
    have hcm := (Finset.mem_filter.mp hc).2
    have hgm := (Finset.mem_filter.mp hg).2
    have hweq : c w = g w := by simpa [f] using congrFun hfg w
    funext x
    by_cases hx : x ∈ e.erase w
    · have hxe := (Finset.mem_erase.mp hx).2
      exact (hcm x hxe w hw).trans (hweq.trans (hgm w hw x hxe))
    · simpa only [f, ite_eq_right hx] using congrFun hfg x

private theorem extension_cover {E : Set (Finset α)} (hsize : ∀ e ∈ E, 2 ≤ e.card)
    (d : Fin q) (S : Finset α) (v : α) :
    (extensions E d S v).card ≤
      (good E d S).card + ∑ i ∈ Finset.range S.card,
        ∑ e ∈ incident E S v i, (bad E d S v e).card := by
  let B := fun i => (incident E S v i).biUnion (bad E d S v)
  have hsub : extensions E d S v ⊆ good E d S ∪ (Finset.range S.card).biUnion B := by
    intro c hc
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hc
    by_cases h : Proper E S c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · unfold Proper at h
      push Not at h
      obtain ⟨e, he, hes, hm⟩ := h
      have hv : v ∈ e := by
        by_contra hv'
        exact hp e he (Finset.subset_erase.mpr ⟨hes, hv'⟩) hm
      have he2 := hsize e he
      have heS := Finset.card_le_card hes
      have hi : e.card - 2 ∈ Finset.range S.card := Finset.mem_range.mpr (by omega)
      have hei : e ∈ incident E S v (e.card - 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hes, he, hv, by omega⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_, hi, Finset.mem_biUnion.mpr ⟨_, hei, Finset.mem_filter.mpr ⟨hc, hm⟩⟩⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro i _
  exact Finset.card_biUnion_le

/-- Iterate the single vertex estimate inside a proper subset of S. -/
private theorem iterate_growth {E : Set (Finset α)} {A : ℕ} {d : Fin q} {S : Finset α}
    (ih : ∀ T ⊂ S, ∀ v ∈ T, 2 * A * (good E d (T.erase v)).card ≤ (good E d T).card)
    {T D : Finset α} (hT : T ⊂ S) (hD : D ⊆ T) :
    (2 * A) ^ (T.card - D.card) * (good E d D).card ≤ (good E d T).card := by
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
    exact (Nat.mul_le_mul_left _ hstep).trans (ih T hT v hv)

private theorem bad_le {E : Set (Finset α)} {A : ℕ} {d : Fin q} {S : Finset α}
    (ih : ∀ T ⊂ S, ∀ v ∈ T, 2 * A * (good E d (T.erase v)).card ≤ (good E d T).card)
    {v : α} (hv : v ∈ S) {i : ℕ} {e : Finset α} (he : e ∈ incident E S v i) :
    (2 * A) ^ i * (bad E d S v e).card ≤ (good E d (S.erase v)).card := by
  obtain ⟨hes', _, hve, hcard⟩ := Finset.mem_filter.mp he
  have hes := Finset.mem_powerset.mp hes'
  have hp : 0 < (e.erase v).card := by
    rw [Finset.card_erase_of_mem hve]
    omega
  obtain ⟨w, hw'⟩ := Finset.card_pos.mp hp
  obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw'
  have hsub : S \ e.erase w ⊆ S.erase v := by
    intro x hx
    obtain ⟨hxS, hx'⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hxS⟩
    intro h
    subst x
    exact hx' (Finset.mem_erase.mpr ⟨hne.symm, hve⟩)
  have hcount : (S.erase v).card - (S \ e.erase w).card = i := by
    have heS := Finset.card_le_card hes
    rw [Finset.card_erase_of_mem hv,
      Finset.card_sdiff_of_subset ((Finset.erase_subset w e).trans hes),
      Finset.card_erase_of_mem hw]
    omega
  have hg := iterate_growth ih (Finset.erase_ssubset hv) hsub
  rw [hcount] at hg
  exact (Nat.mul_le_mul_left _ (bad_injection E d S e hve hw hne)).trans hg

/-- The excess i = |e| - 2 contributes at most A / 2^i times the old count.
All denominator clearing here and in the geometric sum is in the naturals. -/
private theorem layer_le {E : Set (Finset α)} {A : ℕ} {d : Fin q} {S : Finset α}
    (hA : 1 ≤ A) (hdeg : DegreeBound E A)
    (ih : ∀ T ⊂ S, ∀ v ∈ T, 2 * A * (good E d (T.erase v)).card ≤ (good E d T).card)
    {v : α} (hv : v ∈ S) (i : ℕ) :
    2 ^ i * (∑ e ∈ incident E S v i, (bad E d S v e).card) ≤
      A * (good E d (S.erase v)).card := by
  let Z := (good E d (S.erase v)).card
  have hscaled : (2 * A) ^ i * (∑ e ∈ incident E S v i, (bad E d S v e).card) ≤
      A ^ (i + 1) * Z := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _e ∈ incident E S v i, Z := Finset.sum_le_sum fun _ he => bad_le ih hv he
      _ = (incident E S v i).card * Z := Finset.sum_const_nat fun _ _ => rfl
      _ ≤ _ := Nat.mul_le_mul_right Z (incident_card hdeg S v i)
  rw [mul_pow, mul_comm (2 ^ i) (A ^ i), mul_assoc, pow_succ, mul_assoc] at hscaled
  exact Nat.le_of_mul_le_mul_left hscaled (pow_pos hA i)

private theorem dyadic_le (f : ℕ → ℕ) (M : ℕ) (h : ∀ i, 2 ^ i * f i ≤ M)
    (n : ℕ) : (∑ i ∈ Finset.range n, f i) ≤ 2 * M := by
  have aux : 2 ^ n * (∑ i ∈ Finset.range n, f i) + 2 * M ≤ 2 ^ n * (2 * M) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih, h n]
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) aux)
    (pow_pos (by decide : 0 < 2) n)

/-- Adding any prescribed vertex multiplies the number of proper colourings
by at least 2A, for a palette of 4A colours. -/
theorem extension_bound (E : Set (Finset α)) (A : ℕ) (hA : 1 ≤ A)
    (hsize : ∀ e ∈ E, 2 ≤ e.card) (hdeg : DegreeBound E A)
    (d : Fin (4 * A)) (S : Finset α) :
    ∀ v ∈ S, 2 * A * (good E d (S.erase v)).card ≤ (good E d S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v hv
    have hu := (extend_count E d S hv).trans (extension_cover hsize d S v)
    have hsum := dyadic_le (fun i => ∑ e ∈ incident E S v i, (bad E d S v e).card)
      (A * (good E d (S.erase v)).card) (layer_le hA hdeg ih hv) S.card
    linarith only [hu, hsum]

/-- Every finite induced hypergraph can be coloured. The ambient vertex type
need not be finite. -/
theorem finite_colouring (E : Set (Finset α)) (A : ℕ) (hA : 1 ≤ A)
    (hsize : ∀ e ∈ E, 2 ≤ e.card) (hdeg : DegreeBound E A) (S : Finset α) :
    ∃ c : α → Fin (4 * A), Proper E S c := by
  let d : Fin (4 * A) := ⟨0, by omega⟩
  have hpos : 0 < (good E d S).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨v, hv⟩ := hs
        have hprev := ih _ (Finset.erase_ssubset hv)
        exact lt_of_lt_of_le (Nat.mul_pos (by omega) hprev)
          (extension_bound E A hA hsize hdeg d S v hv)
      · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        apply Finset.card_pos.mpr
        refine ⟨fun _ => d, mem_good.mpr ⟨fun _ _ => rfl, ?_⟩⟩
        intro e he hes _
        have hh := Finset.card_le_card hes
        rw [hS, Finset.card_empty] at hh
        have := hsize e he
        omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  exact ⟨c, (mem_good.mp hc).2⟩

private theorem proper_closed (E : Set (Finset α)) (S : Finset α) (q : ℕ) :
    IsClosed {c : α → Fin q | Proper E S c} := by
  let proj : (α → Fin q) → (↥S → Fin q) := fun c x => c x.1
  have hcont : Continuous proj := continuous_pi fun x => continuous_apply x.1
  let K := {c : α → Fin q | Proper E S c}
  have heq : K = proj ⁻¹' (proj '' K) := by
    ext c
    constructor
    · exact fun hc => ⟨c, hc, rfl⟩
    · rintro ⟨f, hf, hfc⟩
      exact proper_congr (show Proper E S f from hf)
        (fun x hx => (congrFun hfc ⟨x, hx⟩).symm)
  change IsClosed K
  rw [heq]
  exact (isClosed_discrete (proj '' K)).preimage hcont

/-- Compactness extends the finite bound to an arbitrary vertex set. -/
theorem exists_colouring (E : Set (Finset α)) (A : ℕ) (hA : 1 ≤ A)
    (hsize : ∀ e ∈ E, 2 ≤ e.card)
    (hdeg : ∀ (v : α) (j : ℕ), 2 ≤ j →
      {e : Finset α | e ∈ E ∧ v ∈ e ∧ e.card = j}.Finite ∧
      {e : Finset α | e ∈ E ∧ v ∈ e ∧ e.card = j}.ncard ≤ A ^ (j - 1)) :
    ∃ c : α → Fin (4 * A), ∀ e ∈ E, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := by
  let K := fun S : Finset α => {c : α → Fin (4 * A) | Proper E S c}
  have hdir : Directed (· ⊇ ·) K := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro c hc e he hes
      exact hc e he (hes.trans Finset.subset_union_left)
    · intro c hc e he het
      exact hc e he (het.trans Finset.subset_union_right)
  have hne : ∀ S, (K S).Nonempty := fun S => finite_colouring E A hA hsize hdeg S
  have hcl : ∀ S, IsClosed (K S) := fun S => proper_closed E S _
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hne (fun S => (hcl S).isCompact) hcl
  refine ⟨c, fun e he => ?_⟩
  have hproper : Proper E e c := Set.mem_iInter.mp hc e
  have hmono := hproper e he (Finset.Subset.refl e)
  unfold Mono at hmono
  push Not at hmono
  exact hmono

end

end Unity.FiniteColour
