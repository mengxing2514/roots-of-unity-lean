module

public import UnityRelations.WeightedFieldDefs
public import UnityRelations.AxisModelDefs
public import UnityRelations.CorrelationMass
public import UnityRelations.CorrelationPositive
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The lattice and model before adjoining prime axes

The ambient additive group is the integral span of the actual complex labels.
The embedding into the complex numbers is the inclusion of this span.
-/

namespace Unity.InitialModel

open Unity.Correlation

noncomputable section

variable {ι : Type} (a : ι → ℂ)

abbrev lattice := Submodule.span ℤ (Set.range a)

def label (i : ι) : lattice a := ⟨a i, Submodule.subset_span (Set.mem_range_self i)⟩

theorem label_generates : AddSubgroup.closure (Set.range (label a)) = ⊤ := by
  let H := AddSubgroup.closure (Set.range (label a))
  have lift (z : ℂ) (hz : z ∈ AddSubgroup.closure (Set.range a)) :
      ∃ y : lattice a, y ∈ H ∧ (y : ℂ) = z := by
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨label a i, AddSubgroup.subset_closure (Set.mem_range_self i), rfl⟩
    | zero => exact ⟨0, H.zero_mem, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨u + v, H.add_mem hu hv, rfl⟩
    | neg x _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨-u, H.neg_mem hu, rfl⟩
  apply top_unique
  intro x _
  have hx : (x : ℂ) ∈ AddSubgroup.closure (Set.range a) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure]
    exact x.property
  obtain ⟨y, hy, he⟩ := lift _ hx
  exact (show y = x from Subtype.ext he) ▸ hy

variable [Fintype ι]

theorem lattice_countable : Countable (lattice a) := by
  have h : Function.Surjective (value (label a)) := by
    intro x
    apply represents
    rw [label_generates]
    exact AddSubgroup.mem_top x
  exact h.countable

variable [Nonempty ι] {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 8)

theorem per_label_le (ι : Type) [Fintype ι] [Nonempty ι] {t : ℝ}
    (ht : 0 < t) : t / Fintype.card ι ≤ t := by
  have h : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact div_le_self ht.le h

def model : Model where
  ι := ι
  G := lattice a
  count := lattice_countable a
  a := label a
  t := fun _ => t / Fintype.card ι
  t_pos _ := div_pos ht (by exact_mod_cast Fintype.card_pos)
  t_lt_one _ := (per_label_le ι ht).trans_lt (hu.trans_lt (by norm_num))

def emb : (model a ht hu).G →+ ℂ := (lattice a).subtype.toAddMonoidHom

theorem emb_injective : Function.Injective (emb a ht hu) :=
  (lattice a).subtype_injective

theorem emb_label (i : ι) : emb a ht hu ((model a ht hu).a i) = a i := rfl

theorem label_mem_range (i : ι) : a i ∈ Set.range (emb a ht hu) :=
  ⟨(model a ht hu).a i, emb_label a ht hu i⟩

theorem generated : AddSubgroup.closure (Set.range (model a ht hu).a) = ⊤ :=
  label_generates a

theorem finite : Module.Finite ℤ (model a ht hu).G :=
  Module.Finite.span_of_finite ℤ (Set.finite_range a)

theorem free : Module.Free ℤ (model a ht hu).G := by
  let _ : Module.Finite ℤ (lattice a) := finite a ht hu
  change Module.Free ℤ (lattice a)
  exact Module.free_of_finite_type_torsion_free'

theorem total_weight : (∑ i, (model a ht hu).t i) = t := by
  change (∑ _i : ι, t / (Fintype.card ι : ℝ)) = t
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem weight_le_half (i : ι) : (model a ht hu).t i ≤ 1 / 2 :=
  (per_label_le ι ht).trans (hu.trans (by norm_num))

end

end Unity.InitialModel
