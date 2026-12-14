module

public import UnityRelations.CorrelationDefs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

/-- The product law for a finite family of independent discrete coordinates. -/
theorem hasSum_pi {D : Type*} {w : ι → D → ℝ} {z : ι → ℝ}
    (hw : ∀ i d, 0 ≤ w i d) (hs : ∀ i, HasSum (w i) (z i)) :
    HasSum (fun u : ι → D => ∏ i, w i (u i)) (∏ i, z i) := by
  refine hasSum_of_isLUB_of_nonneg _ (fun u => prod_nonneg fun i _ => hw i (u i)) ⟨?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    let T := fun i => s.image (fun u => u i)
    have hle : s ⊆ Fintype.piFinset T := by
      intro u hu
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hu
    refine (sum_le_sum_of_subset_of_nonneg hle
      (fun u _ _ => prod_nonneg fun i _ => hw i (u i))).trans ?_
    rw [← Finset.prod_univ_sum T w]
    refine prod_le_prod₀ (fun i _ => sum_nonneg fun d _ => hw i d) fun i _ => ?_
    rw [← (hs i).tsum_eq]
    exact (hs i).summable.sum_le_tsum (T i) (fun d _ => hw i d)
  · intro B hB
    have hlim := tendsto_finsetProd (f := fun i (s : Finset D) => ∑ d ∈ s, w i d)
      (a := z) (x := Filter.atTop) univ (fun i _ => hs i)
    apply le_of_tendsto hlim
    filter_upwards with s
    rw [Finset.prod_univ_sum (fun _ => s) w]
    exact hB (Set.mem_range_self _)

/-- A product of independent nonnegative real measures. -/
theorem hasSum_pair {X Y : Type*} {u : X → ℝ} {v : Y → ℝ} {a b : ℝ}
    (hu : HasSum u a) (hv : HasSum v b) (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) :
    HasSum (fun z : X × Y => u z.1 * v z.2) (a*b) :=
  hu.mul hv (hu.summable.mul_of_nonneg hv.summable hu0 hv0)

theorem weight_nonneg (ht : ∀ i, 0 ≤ t i) (u : Config ι) : 0 ≤ weight t u :=
  prod_nonneg fun i _ => pow_nonneg (ht i) _

theorem hasSum_weight (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    HasSum (weight t) (∏ i, ((1-t i)⁻¹)^2) := by
  apply hasSum_pi (w := fun i (p : ℕ × ℕ) => t i ^ (p.1+p.2))
    (fun i _ => pow_nonneg (ht i) _)
  intro i
  have h := hasSum_geometric_of_lt_one (ht i) (hlt i)
  simpa only [pow_add,pow_two] using hasSum_pair h h
    (fun n => pow_nonneg (ht i) n) (fun n => pow_nonneg (ht i) n)

theorem summable_weight (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    Summable (weight t) := (hasSum_weight ht hlt).summable

theorem summable_restrict {D : Type*} {w : D → ℝ} (hw : Summable w) (P : D → Prop) :
    Summable (fun u => if P u then w u else 0) := by
  refine (hw.indicator {u | P u}).congr fun u => ?_
  by_cases h : P u <;> simp [Set.indicator, h]

theorem F_nonneg (a : ι → G) (ht : ∀ i, 0 ≤ t i) (x : G) : 0 ≤ F a t x := by
  refine tsum_nonneg fun u => ?_
  split
  · exact weight_nonneg ht u
  · exact le_rfl

theorem hasSum_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    HasSum (F a t) (∏ i, ((1-t i)⁻¹)^2) := by
  refine ((hasSum_weight ht hlt).tsum_fiberwise (value a)).congr_fun fun x => ?_
  rw [_root_.tsum_subtype]
  simp [F,Set.indicator]

theorem summable_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    Summable (F a t) := (hasSum_F a ht hlt).summable

theorem tsum_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    ∑' x, F a t x = ∏ i, ((1-t i)⁻¹)^2 := (hasSum_F a ht hlt).tsum_eq

theorem one_le_F_zero (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    1 ≤ F a t 0 := by
  have h := summable_restrict (summable_weight ht hlt) (fun u => value a u = 0)
  refine le_trans ?_ (h.le_tsum (0 : Config ι) (fun u _ => ?_))
  · simp [value,weight]
  · split
    · exact weight_nonneg ht u
    · exact le_rfl

theorem summable_f (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    Summable (f a t) := (summable_F a ht hlt).div_const _

theorem f_nonneg (a : ι → G) (ht : ∀ i, 0 ≤ t i) (x : G) : 0 ≤ f a t x :=
  div_nonneg (F_nonneg a ht x) (F_nonneg a ht 0)

theorem f_zero (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1) :
    f a t 0 = 1 := div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_F_zero a ht hlt)))

end Unity.Correlation
end
