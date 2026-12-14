import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
A set of coordinates determines a binary linear code when the only codeword
vanishing at all those coordinates is zero. A minimal determining set has size
equal to the dimension. Two simultaneous replacements represent the two minors.
-/

namespace UniformCount.DoubleMinor

open Module
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι : Type} [Fintype ι]
variable {V : Submodule 𝔽 (ι → 𝔽)} {B I J D : Finset ι}

theorem bit_one (a : 𝔽) (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> first | rfl | exact False.elim (h rfl)

/-- The projection to the indicated coordinates is injective on the code. -/
def Determines (V : Submodule 𝔽 (ι → 𝔽)) (B : Finset ι) : Prop :=
  ∀ x ∈ V, (∀ i ∈ B, x i = 0) → x = 0

omit [Fintype ι] in
theorem Determines.eq_of_sub (hB : Determines V B) {x y : ι → 𝔽}
    (h : x - y ∈ V) (he : ∀ i ∈ B, x i = y i) : x = y := by
  apply sub_eq_zero.mp
  exact hB _ h (fun i hi => sub_eq_zero.mpr (he i hi))

def project (B : Finset ι) : (ι → 𝔽) →ₗ[𝔽] (B → 𝔽) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Determines.dim_le (hB : Determines V B) : finrank 𝔽 V ≤ B.card := by
  have inj : Function.Injective ((project B).domRestrict V) := by
    intro x y h
    exact Subtype.ext (hB.eq_of_sub (V.sub_mem x.property y.property)
      (fun i hi => congrFun h ⟨i, hi⟩))
  simpa only [finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem exists_basis_slots (V : Submodule 𝔽 (ι → 𝔽)) :
    ∃ B : Finset ι, Determines V B ∧ B.card = finrank 𝔽 V := by
  let choices := Finset.univ.filter (Determines V)
  have all : Determines V Finset.univ := by
    intro x _ hx
    exact funext (fun i => hx i (Finset.mem_univ i))
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image choices Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, all⟩⟩
  have det := (Finset.mem_filter.mp hB).2
  have surj : Function.Surjective ((project B).domRestrict V) := by
    intro u
    apply LinearMap.mem_range.mp
    rw [← Finset.univ_sum_single u]
    apply Submodule.sum_mem
    intro i _
    have fail : ¬ Determines V (B.erase i.val) := by
      intro h
      have small := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact (not_lt_of_ge small) (Finset.card_erase_lt_of_mem i.property)
    unfold Determines at fail
    push Not at fail
    obtain ⟨x, hx, hzero, hne⟩ := fail
    have xi : x i = 1 := by
      apply bit_one
      intro h
      apply hne
      apply det _ hx
      intro j hj
      by_cases he : j = i.val
      · exact he.symm ▸ h
      exact hzero j (Finset.mem_erase.mpr ⟨he, hj⟩)
    refine LinearMap.mem_range.mpr ⟨⟨u i • x, V.smul_mem _ hx⟩, ?_⟩
    funext j
    change (u i) * x j = _
    by_cases he : j = i
    · subst j
      rw [Pi.single_eq_same, xi, mul_one]
    rw [Pi.single_eq_of_ne he, hzero j (Finset.mem_erase.mpr
      ⟨fun h => he (Subtype.ext h), j.property⟩), mul_zero]
  refine ⟨B, det, le_antisymm ?_ det.dim_le⟩
  simpa only [finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_surjective surj

/-- The same new slots D replace either I or J within B. -/
structure Valid (V : Submodule 𝔽 (ι → 𝔽)) (B I J D : Finset ι) : Prop where
  left_sub : I ⊆ B
  right_sub : J ⊆ B
  disjoint : Disjoint I J
  left_card : I.card = D.card
  right_card : J.card = D.card
  left : Determines V ((B \ I) ∪ D)
  right : Determines V ((B \ J) ∪ D)

theorem exists_maximal (hB : Determines V B) :
    ∃ I J D : Finset ι, Valid V B I J D ∧
      ∀ I' J' D', Valid V B I' J' D' → D'.card ≤ D.card := by
  let choices := Finset.univ.filter (fun p : Finset ι × Finset ι × Finset ι =>
    Valid V B p.1 p.2.1 p.2.2)
  have start : Valid V B ∅ ∅ ∅ := by
    exact ⟨by simp, by simp, by simp, rfl, rfl, by simpa, by simpa⟩
  obtain ⟨⟨I, J, D⟩, h, hmax⟩ := Finset.exists_max_image choices (fun p => p.2.2.card)
    ⟨(∅, ∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, start⟩⟩
  refine ⟨I, J, D, (Finset.mem_filter.mp h).2, ?_⟩
  intro I' J' D' h'
  exact hmax (I', J', D') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

/-- Impose the coordinate zero conditions within V. -/
def vanish (V : Submodule 𝔽 (ι → 𝔽)) (C : Finset ι) :
    Submodule 𝔽 (ι → 𝔽) :=
  V ⊓ LinearMap.ker (project C)

omit [Fintype ι] in
theorem mem_vanish {x : ι → 𝔽} {C : Finset ι} :
    x ∈ vanish V C ↔ x ∈ V ∧ ∀ i ∈ C, x i = 0 := by
  change x ∈ V ∧ project C x = 0 ↔ _
  constructor
  · exact fun h => ⟨h.1, fun i hi => congrFun h.2 ⟨i, hi⟩⟩
  · exact fun h => ⟨h.1, funext (fun i => h.2 i i.property)⟩

theorem vanish_dim (V : Submodule 𝔽 (ι → 𝔽)) (C : Finset ι) :
    finrank 𝔽 V ≤ finrank 𝔽 (vanish V C) + C.card := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K := 𝔽) V (LinearMap.ker (project C))
  have h2 := (project C).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (LinearMap.range (project C))
  have h4 := Submodule.finrank_le (V ⊔ LinearMap.ker (project C))
  rw [finrank_pi, Fintype.card_coe] at h3
  unfold vanish
  omega

end

end UniformCount.DoubleMinor
