module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Affine updates for bounded coefficient relations

The coefficient lattice is a finitely generated
integer submodule in a common real inner product space. A leaf uses
one linear map on the disjoint old and new coordinate blocks.

Covolume inequalities and existence of saturated maximizing cuts enter
as hypotheses. The fiber identities, rank estimates, and total projection
and dimension budgets are proved here. The estimates of Gaussian sums
are separate from these lattice updates.
-/

open Module Submodule Finset
open scoped InnerProductSpace
namespace Unity.AffineUpdate
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]
variable {G : Type*} [AddCommGroup G]

/-- Rank-nullity for an integer subgroup, in ambient coordinates. -/
theorem split_rank (J : Submodule ℤ E) [Module.Finite ℤ J] (p : E →ₗ[ℤ] G) :
    finrank ℤ (J.map p) + finrank ℤ (J ⊓ LinearMap.ker p : Submodule ℤ E) = finrank ℤ J := by
  have h := (LinearMap.ker (p.domRestrict J)).finrank_quotient_add_finrank
  rw [(p.domRestrict J).quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict,
    ← Submodule.finrank_map_subtype_eq J (LinearMap.ker (p.domRestrict J)),
    LinearMap.ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

variable [InnerProductSpace ℝ E]

/-- Real directions of an embedded lattice. -/
def directions (L : Submodule ℤ E) : Submodule ℝ E := Submodule.span ℝ (L : Set E)

theorem mem_directions {L : Submodule ℤ E} {x : E} (h : x ∈ L) :
    x ∈ directions L := Submodule.subset_span h

theorem directions_mono {L A : Submodule ℤ E} (h : L ≤ A) :
    directions L ≤ directions A := Submodule.span_mono h

theorem directions_sup (L N : Submodule ℤ E) :
    directions (L ⊔ N) = directions L ⊔ directions N := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨u,mem_directions hu,v,mem_directions hv,rfl⟩
  · exact sup_le (directions_mono le_sup_left) (directions_mono le_sup_right)

variable [FiniteDimensional ℝ E]

def band (V W : Submodule ℝ E) : Submodule ℝ E := V ⊓ Wᗮ

/-- The record on V minus W is exactly the difference of the two
projections, even when x lies in an affine translate of V. -/
theorem band_projection {V W : Submodule ℝ E} (h : W ≤ V) (x : E) :
    (band V W).starProjection x = V.starProjection x - W.starProjection x := by
  have hV := Submodule.sub_starProjection_mem_orthogonal (K := V) x
  have hW := Submodule.sub_starProjection_mem_orthogonal (K := W) x
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨V.sub_mem (V.starProjection_apply_mem x) (h (W.starProjection_apply_mem x)),?_⟩
    have hmem := Wᗮ.sub_mem hW (Submodule.orthogonal_le h hV)
    rw [sub_sub_sub_cancel_left] at hmem
    exact hmem
  · rw [sub_sub_eq_add_sub,add_sub_right_comm]
    apply Submodule.add_mem
    · exact Submodule.orthogonal_le (show band V W ≤ V from inf_le_left) hV
    · have hdual := Submodule.orthogonal_le (show band V W ≤ Wᗮ from inf_le_right)
      rw [Submodule.orthogonal_orthogonal] at hdual
      exact hdual (W.starProjection_apply_mem x)

theorem band_projection_eq_iff {V W : Submodule ℝ E} (h : W ≤ V) {x y : E}
    (hxy : x - y ∈ V) :
    (band V W).starProjection x = (band V W).starProjection y ↔ x-y ∈ W := by
  rw [← sub_eq_zero, ← map_sub, band_projection h,
    Submodule.starProjection_eq_self_iff.mpr hxy, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

def energy (V : Submodule ℝ E) (x : E) : ℝ := ‖V.starProjection x‖^2

theorem energy_split {V W : Submodule ℝ E} (h : W ≤ V) (x : E) :
    energy V x = energy W x + energy (band V W) x := by
  have hmem : (band V W).starProjection x ∈ Wᗮ := ((band V W).starProjection_apply_mem x).2
  have hort := (Submodule.mem_orthogonal W _).mp hmem _ (W.starProjection_apply_mem x)
  have he : V.starProjection x = W.starProjection x + (band V W).starProjection x := by
    rw [band_projection h]; abel
  unfold energy
  rw [he,norm_add_sq_real,hort,mul_zero,add_zero]

theorem energy_mono {V W : Submodule ℝ E} (h : W ≤ V) (x : E) :
    energy W x ≤ energy V x := by
  rw [energy_split h]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem energy_of_fresh {V W : Submodule ℝ E} (h : W ≤ Vᗮ) (x : E) :
    energy (V ⊔ W) x = energy V x + energy W x := by
  have he : band (V ⊔ W) V = W := by
    refine le_antisymm ?_ (le_inf le_sup_right h)
    intro z hz
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz.1
    have hv0 : v = 0 := Submodule.disjoint_def.mp V.orthogonal_disjoint v hv
      (by simpa only [add_sub_cancel_right] using Vᗮ.sub_mem hz.2 (h hw))
    rwa [hv0,zero_add]
  rw [energy_split (show V ≤ V ⊔ W from le_sup_left),he]


/-- Saturation in the ambient lattice (as opposed to its real span). -/
structure Cut (A S : Submodule ℤ E) : Prop where
  le : S ≤ A
  saturated : ∀ ⦃z : E⦄, z ∈ A → z ∈ directions S → z ∈ S

/-- Given a representative, this equality of fibers recovers the affine
lattice after retaining exactly the projection to the discarded directions. -/
theorem cut_fiber {A S : Submodule ℤ E} (hs : Cut A S) (x y : E) :
    (y-x ∈ A ∧
      (band (directions A) (directions S)).starProjection y =
        (band (directions A) (directions S)).starProjection x) ↔ y-x ∈ S := by
  constructor
  · rintro ⟨hA,hp⟩
    exact hs.saturated hA
      ((band_projection_eq_iff (directions_mono hs.le) (mem_directions hA)).mp hp)
  · intro hS
    exact ⟨hs.le hS,(band_projection_eq_iff (directions_mono hs.le)
      (mem_directions (hs.le hS))).mpr (mem_directions hS)⟩

/-- In a joint record one projects to the whole
orthogonal complement. All possible differences are in the cut. -/
theorem joint_fiber {J S : Submodule ℤ E} (hs : Cut J S) {x y : E} (hJ : y-x ∈ J) :
    (directions S)ᗮ.starProjection y = (directions S)ᗮ.starProjection x ↔ y-x ∈ S := by
  rw [← sub_eq_zero,← map_sub,Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]
  exact ⟨hs.saturated hJ,mem_directions⟩

/-- Reading the new coordinates by an actual orthogonal projection. -/
def readNew (N : Submodule ℤ E) : E →ₗ[ℤ] E :=
  (directions N).starProjection.toLinearMap.restrictScalars ℤ

variable {L N : Submodule ℤ E}

theorem readNew_old (ho : directions N ≤ (directions L)ᗮ)
    {x : E} (hx : x ∈ L) : readNew N x = 0 := by
  have hd := Submodule.orthogonal_le ho
  rw [Submodule.orthogonal_orthogonal] at hd
  exact ((directions N).starProjection_apply_eq_zero_iff).mpr (hd (mem_directions hx))

theorem readNew_new {x : E} (hx : x ∈ N) : readNew N x = x := by
  change (directions N).starProjection x = x
  exact Submodule.starProjection_eq_self_iff.mpr (mem_directions hx)

theorem block_kernel (ho : directions N ≤ (directions L)ᗮ) :
    (L ⊔ N) ⊓ LinearMap.ker (readNew N) = L := by
  ext x
  constructor
  · rintro ⟨hx,hk⟩
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    change readNew N (a+c) = 0 at hk
    rw [map_add,readNew_old ho ha,readNew_new hc,zero_add] at hk
    rwa [hk,add_zero]
  · exact fun hx => ⟨(show L ≤ L ⊔ N from le_sup_left) hx,
      LinearMap.mem_ker.mpr (readNew_old ho hx)⟩

theorem block_image (ho : directions N ≤ (directions L)ᗮ) :
    (L ⊔ N).map (readNew N) = N := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hz
    rwa [map_add,readNew_old ho ha,readNew_new hc,zero_add]
  · exact fun hx => ⟨x,(show N ≤ L ⊔ N from le_sup_right) hx,readNew_new hx⟩

/-- The ambient coefficient space has disjoint coordinate blocks. The
restrictions of F to the old and new blocks are the paper's D and Q. -/
def update (L N : Submodule ℤ E) (F : E →ₗ[ℤ] G) : Submodule ℤ E :=
  (L ⊔ N) ⊓ LinearMap.ker F

def oldKernel (L : Submodule ℤ E) (F : E →ₗ[ℤ] G) : Submodule ℤ E :=
  L ⊓ LinearMap.ker F

theorem update_kernel (ho : directions N ≤ (directions L)ᗮ) (F : E →ₗ[ℤ] G) :
    update L N F ⊓ LinearMap.ker (readNew N) = oldKernel L F := by
  unfold update oldKernel
  rw [inf_right_comm,block_kernel ho]

def Feasible (L N : Submodule ℤ E) (F : E →ₗ[ℤ] G) (a₀ : E) (β : G) (x : E) : Prop :=
  x-a₀ ∈ L ⊔ N ∧ F x = β

variable {F : E →ₗ[ℤ] G} {a₀ x y : E} {β : G}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem feasible_iff (hx : Feasible L N F a₀ β x) :
    Feasible L N F a₀ β y ↔ y-x ∈ update L N F := by
  constructor
  · intro hy
    refine ⟨?_,LinearMap.mem_ker.mpr (by rw [map_sub,hx.2,hy.2,sub_self])⟩
    have hm := (L ⊔ N).sub_mem hy.1 hx.1
    rw [sub_sub_sub_cancel_right] at hm
    exact hm
  · rintro ⟨hm,hf⟩
    have hu := (L ⊔ N).add_mem hm hx.1
    rw [sub_add_sub_cancel] at hu
    change F (y-x) = 0 at hf
    rw [map_sub,hx.2,sub_eq_zero] at hf
    exact ⟨hu,hf⟩

/-- Ordinary update: the decoded fiber is the full translate of A[R]. -/
theorem ordinary_fiber {S : Submodule ℤ E} (hs : Cut (update L N F) S)
    (hx : Feasible L N F a₀ β x) :
    (Feasible L N F a₀ β y ∧
        (band (directions (update L N F)) (directions S)).starProjection y =
        (band (directions (update L N F)) (directions S)).starProjection x) ↔ y-x ∈ S := by
  rw [feasible_iff hx]
  exact cut_fiber hs x y

/-- Exceptional update: after the new coefficients are revealed, two
feasible points differ in K₀. Their old projection records agree precisely
when their difference is in the saturated sublattice K*. -/
theorem exceptional_fiber {S : Submodule ℤ E} (ho : directions N ≤ (directions L)ᗮ)
    (hs : Cut (oldKernel L F) S) (hx : Feasible L N F a₀ β x) :
    ((Feasible L N F a₀ β y ∧ readNew N y = readNew N x) ∧
        (band (directions L) (directions S)).starProjection y =
        (band (directions L) (directions S)).starProjection x) ↔ y-x ∈ S := by
  have hk : (Feasible L N F a₀ β y ∧ readNew N y = readNew N x) ↔ y-x ∈ oldKernel L F := by
    rw [feasible_iff hx,← update_kernel ho,Submodule.mem_inf,LinearMap.mem_ker,
      map_sub,sub_eq_zero]
  rw [hk]
  have hsl : S ≤ L := hs.le.trans inf_le_left
  constructor
  · rintro ⟨h0,hp⟩
    exact hs.saturated h0
      ((band_projection_eq_iff (directions_mono hsl) (mem_directions h0.1)).mp hp)
  · exact fun hS => ⟨hs.le hS,(band_projection_eq_iff (directions_mono hsl)
      (mem_directions (hsl hS))).mpr (mem_directions hS)⟩

/-- The projected lattice A/S, kept in the ambient Euclidean space. -/
def quotientImage (A S : Submodule ℤ E) : Submodule ℤ E :=
  A.map ((directions S)ᗮ.starProjection.toLinearMap.restrictScalars ℤ)

/-- A can be smaller than L. This matters when the exceptional record has
an extra, already fixed component perpendicular to the quotient lattice. -/
theorem projection_difference {A S : Submodule ℤ E}
    (hAL : A ≤ L) (hSA : S ≤ A) (hxy : y-x ∈ A) :
    (band (directions L) (directions S)).starProjection y -
    (band (directions L) (directions S)).starProjection x ∈ quotientImage A S := by
  refine Submodule.mem_map.mpr ⟨y-x,hxy,?_⟩
  rw [← map_sub,band_projection (directions_mono (hSA.trans hAL)),
    Submodule.starProjection_eq_self_iff.mpr (mem_directions (hAL hxy))]
  change (directions S)ᗮ.starProjection (y-x) = (y-x) - (directions S).starProjection (y-x)
  exact eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (y-x))


/-- For q = log R and V = log covolume this is the objective defining the extremal sublattice. -/
def score (V : Submodule ℤ E → ℝ) (q : ℝ) (S : Submodule ℤ E) : ℝ :=
  (finrank ℤ S : ℝ)*q - V S

/-- Only the cut properties required below are imposed. -/
structure Maximizes (V : Submodule ℤ E → ℝ) (q : ℝ)
    (A S : Submodule ℤ E) : Prop where
  cut : Cut A S
  best : ∀ J ≤ A, score V q J ≤ score V q S

variable {V : Submodule ℤ E → ℝ} {q ℓ δ : ℝ} {J S : Submodule ℤ E}

omit [FiniteDimensional ℝ E] in
theorem Maximizes.nonneg (hs : Maximizes V q J S) (hv : V ⊥ = 0) : 0 ≤ score V q S := by
  simpa [score,hv] using hs.best ⊥ bot_le

/-- The joint lattice lower bound is a determinant input. The two ranks refer to
the image and the kernel of the actual first-coordinate map. -/
def VolumeBound (V : Submodule ℤ E → ℝ) (ℓ δ : ℝ) (p : E →ₗ[ℤ] G)
    (S : Submodule ℤ E) : Prop :=
  (7 * (finrank ℤ (S.map p) : ℝ) +
    (finrank ℤ (S ⊓ LinearMap.ker p : Submodule ℤ E) : ℝ) / 4)*ℓ - δ ≤ V S

omit [FiniteDimensional ℝ E] in
theorem fine_rank [Module.Finite ℤ S] (p : E →ₗ[ℤ] G)
    (hl : 0 ≤ ℓ) (hv : V ⊥ = 0) (hs : Maximizes V (ℓ/10) J S)
    (hd : VolumeBound V ℓ δ p S) :
    (finrank ℤ S : ℝ)*ℓ ≤ 10*δ := by
  have hz := hs.nonneg hv
  have he := congrArg (fun k : ℕ => (k : ℝ) * ℓ) (split_rank S p)
  simp only [Nat.cast_add] at he
  unfold score at hz
  unfold VolumeBound at hd
  have ha : 0 ≤ (finrank ℤ (S.map p) : ℝ) * ℓ := by positivity
  have hb : 0 ≤ (finrank ℤ (S ⊓ LinearMap.ker p : Submodule ℤ E) : ℝ) * ℓ := by positivity
  linarith

omit [FiniteDimensional ℝ E] in
theorem coarse_rank [Module.Finite ℤ S] (p : E →ₗ[ℤ] G)
    (hl : 0 ≤ ℓ) (hv : V ⊥ = 0) (hs : Maximizes V ℓ J S)
    (hd : VolumeBound V ℓ δ p S) (Z : Submodule ℤ E) [Module.Finite ℤ Z]
    (hz : J ⊓ LinearMap.ker p ≤ Z) :
    (finrank ℤ S : ℝ)*ℓ ≤ 2*(finrank ℤ Z : ℝ)*ℓ + δ := by
  have h0 := hs.nonneg hv
  have he := congrArg (fun k : ℕ => (k : ℝ) * ℓ) (split_rank S p)
  simp only [Nat.cast_add] at he
  have hb := Submodule.finrank_mono ((inf_le_inf_right (LinearMap.ker p) hs.cut.le).trans hz)
  have hb' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb : (_ : ℝ) ≤ _) hl
  have ha : 0 ≤ (finrank ℤ (S.map p) : ℝ) * ℓ := by positivity
  have hb0 : 0 ≤ (finrank ℤ (S ⊓ LinearMap.ker p : Submodule ℤ E) : ℝ) * ℓ := by positivity
  unfold score at h0
  unfold VolumeBound at hd
  linarith

/-- Span over the rationals of all possible changes of the second component. -/
def lowSpace {W : Type*} [AddCommGroup W] [Module ℚ W]
    (S : Submodule ℤ E) (q₂ : E →ₗ[ℤ] W) : Submodule ℚ W :=
  Submodule.span ℚ (S.map q₂ : Set W)

/-- Fix one representative x of a joint record. After undoing the
scaling, q₂ is the map to the second coordinate. Its possible values are
in an explicitly bounded rational affine space through q₂ x. -/
theorem joint_decode {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] [Module.Finite ℤ S]
    (p : E →ₗ[ℤ] G) (q₂ : E →ₗ[ℤ] W) (x : E) (hl : 0 ≤ ℓ) (hv : V ⊥ = 0)
    (hs : Maximizes V (ℓ/10) J S) (hd : VolumeBound V ℓ δ p S) :
    (finrank ℚ (lowSpace S q₂) : ℝ)*ℓ ≤ 10*δ ∧
      ∀ y : E, y-x ∈ J → (directions S)ᗮ.starProjection y =
        (directions S)ᗮ.starProjection x → q₂ y - q₂ x ∈ lowSpace S q₂ := by
  let : Module.IsTorsionFree ℤ W := Module.IsTorsionFree.trans ℚ
  unfold lowSpace
  constructor
  · rw [Submodule.finrank_span_eq_finrank ℚ (S.map q₂)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_map_le q₂ S)) hl).trans
      (fine_rank p hl hv hs hd)
  · intro y hy hp
    rw [← map_sub]
    exact Submodule.subset_span (Submodule.mem_map.mpr
      ⟨y-x,(joint_fiber hs.cut hy).mp hp,rfl⟩)


/-- Comparing an arbitrary candidate in A to the optimal old kernel.
The only volume hypothesis is noncontraction of covolume upon passing
from this kernel to the full lattice, as the projected coordinates are
integral. This proves the update inequality for the maximizing candidate as well. -/
theorem score_update (ho : directions N ≤ (directions L)ᗮ) [Module.Finite ℤ N]
    (hq : 0 ≤ q) {K : Submodule ℤ E} (hk : Maximizes V q (oldKernel L F) K)
    (J : Submodule ℤ E) [Module.Finite ℤ J] (hj : J ≤ update L N F)
    (hdet : V (J ⊓ LinearMap.ker (readNew N)) ≤ V J) :
    score V q J ≤ score V q K + (finrank ℤ N : ℝ)*q := by
  have him : J.map (readNew N) ≤ N :=
    (Submodule.map_mono (hj.trans inf_le_left)).trans (block_image ho).le
  have hr := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Submodule.finrank_mono him) : (_ : ℝ) ≤ _) hq
  have hker : J ⊓ LinearMap.ker (readNew N) ≤ oldKernel L F := by
    rw [← update_kernel ho]
    exact inf_le_inf_right _ hj
  have hmax := hk.best _ hker
  have he := congrArg (fun k : ℕ => (k : ℝ) * q) (split_rank J (readNew N))
  simp only [Nat.cast_add] at he
  unfold score at *
  linarith

/-- One block of fresh coordinates, with its equation in the common
ambient coefficient space. The final vector fixes the sign of each
coordinate once, at its introduction. -/
structure Leaf (E G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup G] where
  old : Submodule ℤ E
  fresh : Submodule ℤ E
  equation : E →ₗ[ℤ] G
  small : Submodule ℤ E
  large : Submodule ℤ E
  oldFG : old.FG
  freshFG : fresh.FG
  orth : directions fresh ≤ (directions old)ᗮ
  smallCut : Cut (update old fresh equation) small
  largeCut : Cut (oldKernel old equation) large

namespace Leaf

variable (s : Leaf E G)

def width : ℝ := finrank ℤ s.fresh

def testedSpace : Submodule ℝ E := band (directions s.old) (directions s.large)

def ordinarySpace : Submodule ℝ E :=
  band (directions (update s.old s.fresh s.equation)) (directions s.small)

def test (x : E) : ℝ := energy s.testedSpace x

def next (x : E) (Y : ℝ) : Submodule ℤ E :=
  if s.width * Y^3 < s.test x then s.large else s.small

def chargedSpace (x : E) (Y : ℝ) : Submodule ℝ E :=
  if s.width * Y^3 < s.test x then s.testedSpace else s.ordinarySpace

def charged (x : E) (Y : ℝ) : ℝ := energy (s.chargedSpace x Y) x

def exceptionalWidth (x : E) (Y : ℝ) : ℝ :=
  if s.width * Y^3 < s.test x then s.width else 0


/-- Once the branch and, if necessary, the new integers are known, the
record is in a translate of this quotient. -/
def payloadLattice (x : E) (Y : ℝ) : Submodule ℤ E :=
  if s.width * Y^3 < s.test x then quotientImage (oldKernel s.old s.equation) s.large
  else quotientImage (update s.old s.fresh s.equation) s.small

theorem payload_translate (x y a₀ : E) (β : G) (Y : ℝ)
    (hx : Feasible s.old s.fresh s.equation a₀ β x)
    (hy : Feasible s.old s.fresh s.equation a₀ β y)
    (hc : s.width * Y^3 < s.test x → readNew s.fresh y = readNew s.fresh x) :
    (s.chargedSpace x Y).starProjection y - (s.chargedSpace x Y).starProjection x ∈
      s.payloadLattice x Y := by
  have ha := (feasible_iff hx).mp hy
  by_cases he : s.width * Y^3 < s.test x
  · rw [payloadLattice,chargedSpace,ite_eq_left he,ite_eq_left he]
    have hk : y-x ∈ oldKernel s.old s.equation := by
      rw [← update_kernel s.orth,Submodule.mem_inf,LinearMap.mem_ker,map_sub,hc he,sub_self]
      exact ⟨ha,rfl⟩
    exact projection_difference inf_le_left s.largeCut.le hk
  · rw [payloadLattice,chargedSpace,ite_eq_right he,ite_eq_right he]
    exact projection_difference le_rfl s.smallCut.le ha

/-- Fix the branch bit and all numerical records of x. The fiber,
with the branch test relaxed on other points, is exactly x + next. -/
theorem decoded_iff (x y a₀ : E) (β : G) (Y : ℝ)
    (hx : Feasible s.old s.fresh s.equation a₀ β x) :
    ((Feasible s.old s.fresh s.equation a₀ β y ∧
      (s.width * Y^3 < s.test x → readNew s.fresh y = readNew s.fresh x)) ∧
      (s.chargedSpace x Y).starProjection y = (s.chargedSpace x Y).starProjection x)
      ↔ y-x ∈ s.next x Y := by
  by_cases he : s.width * Y^3 < s.test x
  · simp only [chargedSpace,next,he,true_implies]
    exact exceptional_fiber s.orth s.largeCut hx
  · simp only [chargedSpace,next,he,false_implies,and_true]
    exact ordinary_fiber s.smallCut hx

/-- An accepted record always retains the generating point, independently
of any later tightening of the coefficient constraints. -/
theorem retains_witness (x a₀ : E) (β : G) (Y : ℝ)
    (hx : Feasible s.old s.fresh s.equation a₀ β x)
    {y : E} (hy : Feasible s.old s.fresh s.equation a₀ β y)
    (hc : s.width * Y^3 < s.test x → readNew s.fresh y = readNew s.fresh x)
    (hp : (s.chargedSpace x Y).starProjection y = (s.chargedSpace x Y).starProjection x) :
    x-y ∈ s.next x Y := by
  have hm := (s.decoded_iff x y a₀ β Y hx).mp ⟨⟨hy,hc⟩,hp⟩
  rw [← neg_sub]
  exact (s.next x Y).neg_mem hm

/-- Local conservation of projection energy. Orthogonality of payments
from different leaves is a consequence, never a hypothesis. -/
theorem energy_step (x : E) (Y : ℝ) :
    s.charged x Y + energy (directions (s.next x Y)) x ≤
      energy (directions s.old) x + energy (directions s.fresh) x := by
  by_cases he : s.width * Y^3 < s.test x
  · rw [charged,chargedSpace,next,ite_eq_left he,ite_eq_left he,testedSpace]
    have h := energy_split (directions_mono (s.largeCut.le.trans inf_le_left)) x
    linarith [show 0 ≤ energy (directions s.fresh) x from sq_nonneg _]
  · rw [charged,chargedSpace,next,ite_eq_right he,ite_eq_right he,ordinarySpace,
      ← energy_of_fresh s.orth]
    have h := energy_split (directions_mono s.smallCut.le) x
    have hle := energy_mono (directions_mono
      (show update s.old s.fresh s.equation ≤ s.old ⊔ s.fresh from inf_le_left)) x
    rw [directions_sup] at hle
    linarith

theorem local_costs (x : E) {Y : ℝ} (hY : 0 ≤ Y) :
    s.exceptionalWidth x Y * Y^3 ≤ s.charged x Y ∧
    s.test x ≤ s.width * Y^3 + s.charged x Y := by
  have h0 : 0 ≤ s.charged x Y := sq_nonneg _
  by_cases he : s.width * Y^3 < s.test x
  · have he' : s.charged x Y = s.test x := by rw [charged,chargedSpace,ite_eq_left he]; rfl
    rw [exceptionalWidth,ite_eq_left he,he']
    exact ⟨he.le,le_add_of_nonneg_left (by unfold width; positivity)⟩
  · rw [exceptionalWidth,ite_eq_right he,zero_mul]
    exact ⟨h0,(le_of_not_gt he).trans (le_add_of_nonneg_right h0)⟩


/-- The remaining determinant inputs. The first two lines are the
maximality of the chosen cuts. The last is the covolume inequality for
projection onto new integer coordinates, applied to the ordinary cut. -/
structure Volumes (V : Submodule ℤ E → ℝ) (q : ℝ) : Prop where
  ordinary : ∀ J ≤ update s.old s.fresh s.equation, score V q J ≤ score V q s.small
  core : ∀ J ≤ oldKernel s.old s.equation, score V q J ≤ score V q s.large
  det : V (s.small ⊓ LinearMap.ker (readNew s.fresh)) ≤ V s.small

def loss (V : Submodule ℤ E → ℝ) (q : ℝ) := score V q s.old - score V q s.large

theorem next_best (hv : s.Volumes V q) (x : E) (Y : ℝ) :
    ∀ J ≤ s.next x Y, score V q J ≤ score V q (s.next x Y) := by
  unfold next
  split
  · exact fun J h => hv.core J (h.trans s.largeCut.le)
  · exact fun J h => hv.ordinary J (h.trans s.smallCut.le)

/-- The cost of the old kernel is recovered in both branches. -/
theorem loss_step (hv : s.Volumes V q) (hq : 0 ≤ q) (x : E) (Y : ℝ) :
    s.loss V q + score V q (s.next x Y) ≤ score V q s.old + s.width*q := by
  have hi : Maximizes V q (oldKernel s.old s.equation) s.large := ⟨s.largeCut,hv.core⟩
  let : Module.Finite ℤ s.fresh := Module.Finite.iff_fg.mpr s.freshFG
  let : Module.Finite ℤ s.small := Module.Finite.iff_fg.mpr
    ((s.oldFG.sup s.freshFG).of_le (s.smallCut.le.trans inf_le_left))
  have hm := score_update s.orth hq hi s.small s.smallCut.le hv.det
  unfold loss next width
  split
  · have hn : 0 ≤ (finrank ℤ s.fresh : ℝ)*q := by positivity
    linarith
  · linarith

end Leaf

/-- All coefficient blocks lie in a fixed Euclidean space. Earlier
coordinates keep their original signs. The fresh block is orthogonal
to all coordinates already introduced. Retirements are admitted as
steps having zero equation and full cuts. -/
structure Trace (E G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup G] (x : E) (Y : ℝ) (n : ℕ) where
  step : ℕ → Leaf E G
  active : ℕ → Submodule ℤ E
  seen : ℕ → Submodule ℤ E
  start : active 0 = ⊥
  empty : seen 0 = ⊥
  before : ∀ i < n, active i = (step i).old
  after : ∀ i < n, active (i+1) = (step i).next x Y
  extend : ∀ i < n, seen (i+1) = seen i ⊔ (step i).fresh
  unused : ∀ i < n, directions (step i).fresh ≤ (directions (seen i))ᗮ

namespace Trace

variable {Y : ℝ} {n : ℕ} (tr : Trace E G x Y n)

theorem seen_fg {i : ℕ} (hi : i ≤ n) : (tr.seen i).FG := by
  induction i with
  | zero => rw [tr.empty]; exact Submodule.fg_bot
  | succ i ih =>
    rw [tr.extend i hi]
    exact (ih (by omega)).sup (tr.step i).freshFG

/-- Count distinct introduced coordinates by the actual ranks of the
integer blocks, including coordinates introduced after a retirement. -/
theorem total_width :
    ∑ i ∈ range n, (tr.step i).width = (finrank ℤ (tr.seen n) : ℝ) := by
  have hsum : ∀ i ∈ range n, (tr.step i).width =
      (finrank ℤ (tr.seen (i+1)) : ℝ) - (finrank ℤ (tr.seen i) : ℝ) := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [tr.extend i hi']
    let : Module.Finite ℤ (tr.seen i ⊔ (tr.step i).fresh : Submodule ℤ E) :=
      Module.Finite.iff_fg.mpr ((tr.seen_fg hi'.le).sup (tr.step i).freshFG)
    have he := split_rank (tr.seen i ⊔ (tr.step i).fresh) (readNew (tr.step i).fresh)
    rw [block_kernel (tr.unused i hi'),block_image (tr.unused i hi')] at he
    rw [← he,Nat.cast_add,add_sub_cancel_right]
    rfl
  rw [sum_congr rfl hsum, sum_range_sub (fun i => (finrank ℤ (tr.seen i) : ℝ)),tr.empty]
  simp

theorem active_best (hv : ∀ i < n, (tr.step i).Volumes V q)
    {i : ℕ} (hi : i ≤ n) :
    ∀ J ≤ tr.active i, score V q J ≤ score V q (tr.active i) := by
  cases i with
  | zero =>
    intro J hj
    rw [tr.start] at hj ⊢
    rw [le_bot_iff.mp hj]
  | succ i =>
    rw [tr.after i hi]
    exact (tr.step i).next_best (hv i hi) x Y

theorem loss_nonneg (hv : ∀ i < n, (tr.step i).Volumes V q)
    {i : ℕ} (hi : i < n) : 0 ≤ (tr.step i).loss V q := by
  have ho := tr.active_best hv hi.le
  rw [tr.before i hi] at ho
  exact sub_nonneg.mpr (ho _ ((tr.step i).largeCut.le.trans inf_le_left))

/-- The total deficit bound, proved by summing the volume comparisons derived
from the actual kernels. q is log R. -/
theorem total_loss (hv : ∀ i < n, (tr.step i).Volumes V q) (h0 : V ⊥ = 0) (hq : 0 ≤ q) :
    ∑ i ∈ range n, (tr.step i).loss V q ≤ (finrank ℤ (tr.seen n) : ℝ)*q := by
  have hsum : (∑ i ∈ range n, (tr.step i).loss V q) ≤
      ∑ i ∈ range n, ((score V q (tr.active i) - score V q (tr.active (i+1))) +
        (tr.step i).width*q) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [tr.before i hi',tr.after i hi']
    linarith [(tr.step i).loss_step (hv i hi') hq x Y]
  have hzero : score V q (⊥ : Submodule ℤ E) = 0 := by simp [score,h0]
  have hlast := tr.active_best hv (le_refl n) ⊥ bot_le
  rw [sum_add_distrib,sum_range_sub' (fun i => score V q (tr.active i)),
    ← sum_mul,tr.total_width,tr.start,hzero] at hsum
  linarith

theorem free_dimensions (hv : ∀ i < n, (tr.step i).Volumes V (10*ℓ))
    (h0 : V ⊥ = 0) (hl : 0 < ℓ) (d : ℕ → ℕ)
    (hd : ∀ i < n, (d i : ℝ)*ℓ ≤ 10*(tr.step i).loss V (10*ℓ)) :
    ∑ i ∈ range n, (d i : ℝ) ≤ 100 * (finrank ℤ (tr.seen n) : ℝ) := by
  have hsum := sum_le_sum (s := range n) (fun i hi => hd i (mem_range.mp hi))
  rw [← sum_mul,← mul_sum] at hsum
  apply le_of_mul_le_mul_right _ hl
  linarith [tr.total_loss hv h0 (by positivity)]


theorem active_le_seen {i : ℕ} (hi : i ≤ n) : tr.active i ≤ tr.seen i := by
  induction i with
  | zero => rw [tr.start]; exact bot_le
  | succ i ih =>
    have h := ih (by omega)
    rw [tr.before i hi] at h
    rw [tr.after i hi,tr.extend i hi,Leaf.next]
    split
    · exact (tr.step i).largeCut.le.trans (inf_le_left.trans (h.trans le_sup_left))
    · exact (tr.step i).smallCut.le.trans (inf_le_left.trans (sup_le_sup_right h _))

/-- At step i the input consists only of the coordinates already seen,
including the new block at i. The test on this partial vector agrees with
the one on the final vector. -/
def current (i : ℕ) : E := (directions (tr.seen (i+1))).starProjection x

theorem test_current {i : ℕ} (hi : i < n) :
    (tr.step i).test (tr.current i) = (tr.step i).test x := by
  have hm := tr.active_le_seen hi.le
  rw [tr.before i hi] at hm
  have he : (tr.step i).testedSpace ≤ directions (tr.seen (i+1)) := by
    rw [tr.extend i hi]
    exact inf_le_left.trans (directions_mono (hm.trans le_sup_left))
  have hc := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le he) x
  unfold current Leaf.test energy
  rw [ContinuousLinearMap.comp_apply] at hc
  rw [hc]

/-- The update on the actual partial vector retains it for any choice of
an affine representative whose numerical records match. -/
theorem retains_current {i : ℕ} (hi : i < n) (a₀ y : E) (β : G)
    (hx : Feasible (tr.step i).old (tr.step i).fresh (tr.step i).equation a₀ β (tr.current i))
    (hy : Feasible (tr.step i).old (tr.step i).fresh (tr.step i).equation a₀ β y)
    (hc : (tr.step i).width * Y^3 < (tr.step i).test (tr.current i) →
      readNew (tr.step i).fresh y = readNew (tr.step i).fresh (tr.current i))
    (hp : ((tr.step i).chargedSpace (tr.current i) Y).starProjection y =
      ((tr.step i).chargedSpace (tr.current i) Y).starProjection (tr.current i)) :
    tr.current i - y ∈ tr.active (i+1) := by
  have hm := (tr.step i).retains_witness (tr.current i) a₀ β Y hx hy hc hp
  rw [tr.after i hi,Leaf.next]
  rwa [Leaf.next,tr.test_current hi] at hm

/-- The total projection cost is controlled by one squared norm. The proof pays
each step from the old active energy and the fresh energy; both sums
telescope, using only local freshness and the two explicit branches. -/
theorem total_charged :
    ∑ i ∈ range n, (tr.step i).charged x Y ≤ ‖x‖^2 := by
  have hsum : (∑ i ∈ range n, (tr.step i).charged x Y) ≤
      ∑ i ∈ range n, ((energy (directions (tr.active i)) x -
        energy (directions (tr.active (i+1))) x) +
        (energy (directions (tr.seen (i+1))) x - energy (directions (tr.seen i)) x)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [tr.before i hi',tr.after i hi',tr.extend i hi',directions_sup,
      energy_of_fresh (tr.unused i hi')]
    linarith [(tr.step i).energy_step x Y]
  rw [sum_add_distrib,sum_range_sub' (fun i => energy (directions (tr.active i)) x),
    sum_range_sub (fun i => energy (directions (tr.seen i)) x),tr.start,tr.empty] at hsum
  have hu : energy (directions (tr.seen n)) x ≤ ‖x‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((directions (tr.seen n)).norm_starProjection_apply_le x) 2
  have hl : 0 ≤ energy (directions (tr.active n)) x := sq_nonneg _
  linarith

/-- The energy budget, including the total size of the branches on which
all new integers are sent explicitly. Here H is an upper bound on each
absolute coefficient, and the final rank is the number of coefficients. -/
theorem energy_budget {H : ℝ} (hY : 0 < Y)
    (hx : ‖x‖^2 ≤ (finrank ℤ (tr.seen n) : ℝ)*H^2) :
    (∑ i ∈ range n, (tr.step i).charged x Y) ≤ (finrank ℤ (tr.seen n) : ℝ)*H^2 ∧
    (∑ i ∈ range n, (tr.step i).exceptionalWidth x Y) ≤
        (finrank ℤ (tr.seen n) : ℝ)*H^2 / Y^3 ∧
    (∑ i ∈ range n, (tr.step i).test x) / Y^6 ≤
        (finrank ℤ (tr.seen n) : ℝ) / Y^3 + (finrank ℤ (tr.seen n) : ℝ)*H^2 / Y^6 := by
  have hbase := tr.total_charged.trans hx
  refine ⟨hbase,?_,?_⟩
  · rw [le_div_iff₀ (by positivity : 0 < Y^3),sum_mul]
    exact (sum_le_sum fun i _ => ((tr.step i).local_costs x hY.le).1).trans hbase
  · have hs := sum_le_sum (s := range n) (fun i _ => ((tr.step i).local_costs x hY.le).2)
    rw [sum_add_distrib,← sum_mul,tr.total_width] at hs
    apply (div_le_div_of_nonneg_right (hs.trans (add_le_add_right hbase _))
      (by positivity : 0 ≤ Y^6)).trans
    rw [add_div]
    have hq : (finrank ℤ (tr.seen n) : ℝ)*Y^3/Y^6 =
        (finrank ℤ (tr.seen n) : ℝ)/Y^3 := by
      rw [show Y^6 = Y^3*Y^3 by ring]
      exact mul_div_mul_right _ _ (by positivity : Y^3 ≠ 0)
    exact le_of_eq (by rw [hq])


/-- Combine the actual joint projections with the total deficit bound. We can use one
ambient space for every joint lattice by padding the finite sequence
with zero coordinates. No per-leaf rank bounds are assumed here. -/
theorem low_dimension_budget {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (hv : ∀ i < n, (tr.step i).Volumes V (10*ℓ)) (h0 : V ⊥ = 0) (hl : 0 < ℓ)
    (vol : Submodule ℤ U → ℝ) (hv0 : vol ⊥ = 0)
    (J S : ℕ → Submodule ℤ U) (p : ℕ → U →ₗ[ℤ] U) (q₂ : ℕ → U →ₗ[ℤ] W)
    (hfg : ∀ i < n, (S i).FG)
    (hf : ∀ i < n, Maximizes vol (ℓ/10) (J i) (S i))
    (hd : ∀ i < n, VolumeBound vol ℓ ((tr.step i).loss V (10*ℓ)) (p i) (S i)) :
    ∑ i ∈ range n, (finrank ℚ (lowSpace (S i) (q₂ i)) : ℝ) ≤
      100 * (finrank ℤ (tr.seen n) : ℝ) := by
  refine tr.free_dimensions hv h0 hl (fun i => finrank ℚ (lowSpace (S i) (q₂ i))) ?_
  intro i hi
  let : Module.Finite ℤ (S i) := Module.Finite.iff_fg.mpr (hfg i hi)
  exact (joint_decode (p i) (q₂ i) 0 hl.le hv0 (hf i hi) (hd i hi)).1

end Trace

end
end Unity.AffineUpdate
