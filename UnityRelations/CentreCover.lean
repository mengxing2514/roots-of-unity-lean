module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Recovering a support from a set of centres

In one row, `X` is the true support, `W` consists of the known points and `Y`
is the finite candidate set.  The component argument uses the actual graph
on `X`, including all its points in `W`.  A component of centres that misses
`W` at distance `5 * R` has a disjoint share of the total weight.
-/

namespace Unity.CentreCover

open Finset Relation
open scoped Classical

variable {α : Type*} [PseudoMetricSpace α]

/-- The closed neighbourhood inside a finite set. -/
noncomputable def near (X : Finset α) (r : ℝ) (c : α) : Finset α :=
  X.filter fun x => dist c x ≤ r

/-- Two vertices in the indicated graph are joined at distance at most `r`. -/
def step (V : Finset α) (r : ℝ) (x y : α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ dist x y ≤ r

/-- Vertex set of the connected component through `c ∈ V`. -/
noncomputable def component (V : Finset α) (r : ℝ) (c : α) : Finset α :=
  V.filter fun x => ReflTransGen (step V r) c x

/-- All distinct components with no edge to a known point. -/
noncomputable def freeComponents (C W : Finset α) (r : ℝ) : Finset (Finset α) :=
  (C.image (component C r)).filter fun S => ∀ c ∈ S, ∀ w ∈ W, r < dist c w

/-- The union of closed balls around the points of `S`, restricted to `Y`. -/
noncomputable def region (Y : Finset α) (r : ℝ) (S : Finset α) : Finset α :=
  Y.filter fun x => ∃ c ∈ S, dist c x ≤ r

/-- The reconstructed candidates depend only on public data and the centres. -/
noncomputable def window (Y W C : Finset α) (R : ℝ) : Finset α :=
  (Y ∩ W) ∪ region Y (2 * R) C

variable {V X Y W C S T : Finset α} {r R : ℝ} {a b x : α}

theorem mem_near : x ∈ near X r a ↔ x ∈ X ∧ dist a x ≤ r :=
  mem_filter

theorem mem_component :
    x ∈ component V r a ↔ x ∈ V ∧ ReflTransGen (step V r) a x :=
  mem_filter

theorem mem_region :
    x ∈ region Y r S ↔ x ∈ Y ∧ ∃ c ∈ S, dist c x ≤ r :=
  mem_filter

theorem mem_freeComponents :
    S ∈ freeComponents C W r ↔
      (∃ c ∈ C, component C r c = S) ∧ ∀ c ∈ S, ∀ w ∈ W, r < dist c w := by
  simp only [freeComponents, mem_filter, mem_image]

private theorem reverse_path (h : ReflTransGen (step V r) a b) :
    ReflTransGen (step V r) b a := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    exact .head ⟨huv.2.1, huv.1, (dist_comm v u).trans_le huv.2.2⟩ ih

theorem component_eq_of_mem (hx : x ∈ component V r a) :
    component V r x = component V r a := by
  have hpath := (mem_component.mp hx).2
  ext z
  rw [mem_component, mem_component]
  exact ⟨fun hz => ⟨hz.1, hpath.trans hz.2⟩,
    fun hz => ⟨hz.1, (reverse_path hpath).trans hz.2⟩⟩

/-- Any common point of two closed neighbourhoods gives a path of length
at most two in the true graph. -/
theorem exists_centres (X W : Finset α) (hR : 0 ≤ R) :
    ∃ C : Finset α, C ⊆ X \ W ∧
      (C : Set α).PairwiseDisjoint (near X R) ∧
      ∀ x ∈ X, x ∉ W → ∃ c ∈ C, ∃ z ∈ X, dist c z ≤ R ∧ dist x z ≤ R := by
  let F := (X \ W).powerset.filter fun (A : Finset α) => (A : Set α).PairwiseDisjoint (near X R)
  have hF : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro i hi
    exact (notMem_empty i hi).elim
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image card hF
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hC
  have hsub' := mem_powerset.mp hsub
  refine ⟨C, hsub', hdis, ?_⟩
  intro x hx hxW
  by_contra hfail
  have hxc : x ∉ C := by
    intro h
    exact hfail ⟨x, h, x, hx, (dist_self x).trans_le hR, (dist_self x).trans_le hR⟩
  have hsep : ∀ c ∈ C, Disjoint (near X R c) (near X R x) := by
    intro c hc
    refine disjoint_left.mpr ?_
    intro z hz hzx
    exact hfail ⟨c, hc, z, (mem_near.mp hz).1, (mem_near.mp hz).2, (mem_near.mp hzx).2⟩
  have hin : insert x C ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_sdiff.mpr ⟨hx, hxW⟩) hsub'), ?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with hi_eq | hiC <;> rcases mem_insert.mp hj with hj_eq | hjC
    · exact (hij (hi_eq.trans hj_eq.symm)).elim
    · rw [hi_eq]
      exact (hsep j hjC).symm
    · rw [hj_eq]
      exact hsep i hiC
    · exact hdis hiC hjC hij
  exact (card_lt_card (ssubset_insert hxc)).not_ge (hmax _ hin)

theorem metric_cover
    (htwo : ∀ x ∈ X, x ∉ W → ∃ c ∈ C, ∃ z ∈ X, dist c z ≤ R ∧ dist x z ≤ R) :
    ∀ x ∈ X, x ∉ W → ∃ c ∈ C, dist c x ≤ 2 * R := by
  intro x hx hxW
  obtain ⟨c, hc, z, _, hcz, hxz⟩ := htwo x hx hxW
  exact ⟨c, hc, by linarith only [hcz, hxz, dist_triangle_right c x z]⟩

omit [PseudoMetricSpace α] in
/-- A weighted packing estimate for any disjoint family in `X`. -/
theorem packing {ι : Type*} {I : Finset ι} {B : ι → Finset α}
    {w : α → ℝ} {D : ℝ} (hw : ∀ x ∈ X, 0 ≤ w x) (hD : 0 < D)
    (hsub : ∀ i ∈ I, B i ⊆ X) (hdis : (I : Set ι).PairwiseDisjoint B)
    (hwt : ∀ i ∈ I, D ≤ ∑ x ∈ B i, w x) :
    (I.card : ℝ) ≤ (∑ x ∈ X, w x) / D := by
  apply (le_div_iff₀ hD).mpr
  calc
    (I.card : ℝ) * D = ∑ _i ∈ I, D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, ∑ x ∈ B i, w x := sum_le_sum hwt
    _ = ∑ x ∈ I.biUnion B, w x := (sum_biUnion hdis).symm
    _ ≤ ∑ x ∈ X, w x :=
      sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hsub) (fun x hx _ => hw x hx)

/-- A true path starting in a free component stays within `2 * R` of
that same component of centres.  In particular it never visits `W`. -/
theorem path_near_free
    (hR : 0 ≤ R) (ha : a ∈ C)
    (hfree : ∀ c ∈ component C (5 * R) a, ∀ w ∈ W, 5 * R < dist c w)
    (hcover : ∀ y ∈ X, y ∉ W → ∃ c ∈ C, dist c y ≤ 2 * R)
    (hpath : ReflTransGen (step X R) a x) :
    x ∉ W ∧ ∃ c ∈ component C (5 * R) a, dist c x ≤ 2 * R := by
  have start : a ∈ component C (5 * R) a := mem_component.mpr ⟨ha, .refl⟩
  induction hpath with
  | refl =>
    refine ⟨?_, a, start, by rw [dist_self]; linarith⟩
    intro haW
    have h := hfree a start a haW
    rw [dist_self] at h
    linarith
  | @tail u v _ huv ih =>
    obtain ⟨_, c, hc, hcu⟩ := ih
    have hcv : dist c v ≤ 3 * R := by
      linarith only [dist_triangle c u v, hcu, huv.2.2]
    have hvW : v ∉ W := by
      intro hv
      linarith only [hR, hcv, hfree c hc v hv]
    obtain ⟨b, hb, hbv⟩ := hcover v huv.2.1 hvW
    refine ⟨hvW, b, mem_component.mpr ⟨hb, ?_⟩, hbv⟩
    obtain ⟨hcC, hpath⟩ := mem_component.mp hc
    exact .tail hpath ⟨hcC, hb, by linarith only [dist_triangle_right c b v, hcv, hbv]⟩

/-- Each free component of centres contains a centre whose entire true
component avoids `W` and lies in the indicated union of closed balls. -/
theorem free_contains_component
    (hR : 0 ≤ R) (hCX : C ⊆ X \ W)
    (hcover : ∀ y ∈ X, y ∉ W → ∃ c ∈ C, dist c y ≤ 2 * R)
    (hS : S ∈ freeComponents C W (5 * R)) :
    ∃ a ∈ X, Disjoint (component X R a) W ∧
      component X R a ⊆ region X (2 * R) S := by
  obtain ⟨⟨a, ha, rfl⟩, hfree⟩ := mem_freeComponents.mp hS
  refine ⟨a, (mem_sdiff.mp (hCX ha)).1, disjoint_left.mpr ?_, ?_⟩
  · intro x hx
    exact (path_near_free hR ha hfree hcover (mem_component.mp hx).2).1
  · intro x hx
    obtain ⟨hxX, hp⟩ := mem_component.mp hx
    exact mem_region.mpr ⟨hxX, (path_near_free hR ha hfree hcover hp).2⟩

/-- Distinct components have disjoint unions of closed `2 * R` balls:
any overlap would join two of their centres by a single edge. -/
theorem regions_disjoint (X C W : Finset α) (hR : 0 ≤ R) :
    (freeComponents C W (5 * R) : Set (Finset α)).PairwiseDisjoint
      (region X (2 * R)) := by
  intro S hS T hT hne
  refine disjoint_left.mpr ?_
  intro x hxs hxt
  obtain ⟨⟨a, _, rfl⟩, _⟩ := mem_freeComponents.mp hS
  obtain ⟨⟨b, _, rfl⟩, _⟩ := mem_freeComponents.mp hT
  obtain ⟨_, c, hc, hcx⟩ := mem_region.mp hxs
  obtain ⟨_, d, hd, hdx⟩ := mem_region.mp hxt
  obtain ⟨hcC, hpc⟩ := mem_component.mp hc
  have hdC := (mem_component.mp hd).1
  have hcd : dist c d ≤ 5 * R := by
    linarith only [dist_triangle_right c d x, hcx, hdx, hR]
  have hd' : d ∈ component C (5 * R) a :=
    mem_component.mpr ⟨hdC, .tail hpc ⟨hcC, hdC, hcd⟩⟩
  exact hne ((component_eq_of_mem hd').symm.trans (component_eq_of_mem hd))

theorem free_count
    {w : α → ℝ} {K : ℝ} (hR : 0 ≤ R) (hw : ∀ x ∈ X, 0 ≤ w x)
    (hK : 0 < K) (hCX : C ⊆ X \ W)
    (hcover : ∀ y ∈ X, y ∉ W → ∃ c ∈ C, dist c y ≤ 2 * R)
    (hlarge : ∀ a ∈ X, Disjoint (component X R a) W →
      K < ∑ x ∈ component X R a, w x) :
    ((freeComponents C W (5 * R)).card : ℝ) ≤ (∑ x ∈ X, w x) / K := by
  refine packing hw hK ?_ (regions_disjoint X C W hR) ?_
  · intro S _ x hx
    exact (mem_region.mp hx).1
  · intro S hS
    obtain ⟨a, ha, hdis, hsub⟩ := free_contains_component hR hCX hcover hS
    exact (hlarge a ha hdis).le.trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hw x (mem_region.mp hx).1))

/-- The centre reconstruction and both weight bounds in one row.
The two density assumptions are on the true support.  The output window
can be formed from the candidates, the known set and the listed centres. -/
theorem centre_cover
    {w : α → ℝ} {D K : ℝ} (hXY : X ⊆ Y) (hR : 0 ≤ R)
    (hw : ∀ x ∈ X, 0 ≤ w x) (hD : 0 < D) (hK : 0 < K)
    (hnear : ∀ c ∈ X, c ∉ W → D ≤ ∑ x ∈ near X R c, w x)
    (hlarge : ∀ a ∈ X, Disjoint (component X R a) W →
      K < ∑ x ∈ component X R a, w x) :
    ∃ C : Finset α, C ⊆ X \ W ∧
      (C : Set α).PairwiseDisjoint (near X R) ∧
      (C.card : ℝ) ≤ (∑ x ∈ X, w x) / D ∧
      X ⊆ window Y W C R ∧
      ((freeComponents C W (5 * R)).card : ℝ) ≤ (∑ x ∈ X, w x) / K := by
  obtain ⟨C, hCX, hdis, htwo⟩ := exists_centres X W hR
  have hcover := metric_cover htwo
  refine ⟨C, hCX, hdis, ?_, ?_, free_count hR hw hK hCX hcover hlarge⟩
  · refine packing hw hD ?_ hdis ?_
    · intro c _ x hx
      exact (mem_near.mp hx).1
    · intro c hc
      obtain ⟨hcX, hcW⟩ := mem_sdiff.mp (hCX hc)
      exact hnear c hcX hcW
  · intro x hx
    by_cases hxW : x ∈ W
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hXY hx, hxW⟩))
    · exact mem_union.mpr (.inr (mem_region.mpr ⟨hXY hx, hcover x hx hxW⟩))

end Unity.CentreCover
