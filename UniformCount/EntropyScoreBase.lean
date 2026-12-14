import UniformCount.Score
import Mathlib.LinearAlgebra.Countable
import PFR.ForMathlib.Entropy.RuzsaDist

/-!
Shannon entropy of a sum selected by independent fair bits.  We keep the
multiplicity of each outcome.  A finite uniform sample represents the law
when its multiset of outcomes agrees with the multiset of all subset sums.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace UniformCount
noncomputable section
namespace FairSum

/-- Every subset of occurrences contributes one outcome, even in a tie. -/
def outcomes (A : Multiset ℂ) : Multiset ℂ := A.powerset.map Multiset.sum

theorem outcomes_cons (v : ℂ) (A : Multiset ℂ) :
    outcomes (v ::ₘ A) = outcomes A + (outcomes A).map (v + ·) := by
  simp [outcomes, Multiset.powerset_cons, Multiset.map_add, Multiset.map_map]

/-- The pushforward of the uniform law on choices of a subset. -/
def law (A : Multiset ℂ) : Measure ℂ :=
  ((outcomes A).card : ℝ≥0∞)⁻¹ • ((outcomes A).map Measure.dirac).sum

/-- Shannon entropy in natural units. -/
def nats (A : Multiset ℂ) := measureEntropy (law A)

abbrev unif (Ω : Type) [MeasurableSpace Ω] := uniformOn (Set.univ : Set Ω)

def Represents {Ω : Type} [Fintype Ω] (A : Multiset ℂ) (f : Ω → ℂ) : Prop :=
  Finset.univ.val.map f = outcomes A

theorem Represents.entropy {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {A : Multiset ℂ} {f : Ω → ℂ} (hf : Represents A f) :
    nats A = H[f; unif Ω] := by
  have hu : unif Ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count := by
    ext s
    rw [unif, uniformOn_univ, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  unfold Represents at hf
  rw [nats, law, ← hf, entropy_def, hu,
      Measure.map_smul _ (measurable_of_countable f).aemeasurable,
      Measure.count, Measure.map_sum (measurable_of_countable f).aemeasurable,
      Measure.sum_fintype, Multiset.card_map, Multiset.map_map]
  simp_rw [Measure.map_dirac]
  rfl

def coin {G : Type} [Zero G] (v : G) : Bool → G := fun b => if b then v else 0

def extend {G Ω : Type} [AddCommGroup G] (v : G) (f : Ω → G) : Bool × Ω → G :=
  fun p => coin v p.1 + f p.2

theorem Represents.extend {G Ω : Type} [AddCommGroup G] [Fintype Ω]
    {A : Multiset ℂ} (e : G →+ ℂ) (v : G) {f : Ω → G}
    (hf : Represents A (e ∘ f)) :
    Represents (e v ::ₘ A) (e ∘ FairSum.extend v f) := by
  have hb : (Finset.univ : Finset Bool).val = false ::ₘ true ::ₘ 0 := by
    rw [Fintype.univ_bool, Multiset.cons_swap]
    rfl
  unfold Represents at hf ⊢
  rw [outcomes_cons, ← hf, ← Finset.univ_product_univ, Finset.product_val, hb,
    Multiset.cons_product, Multiset.cons_product]
  simp [Multiset.map_add, Multiset.map_map,
    Function.comp_def, FairSum.extend, coin]

theorem represents_zero : Represents 0 (fun _ : Unit => (0 : ℂ)) := by
  simp [Represents, outcomes]

theorem exists_represents (A : Multiset ℂ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → ℂ), Represents A f := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, _, represents_zero⟩
  | cons v A ih =>
    obtain ⟨Ω, inst, ne, f, hf⟩ := ih
    exact ⟨Bool × Ω, inferInstance, inferInstance, extend v f,
      Represents.extend (AddMonoidHom.id ℂ) v (f := f) hf⟩

theorem nats_zero : nats 0 = 0 := by
  rw [represents_zero.entropy, entropy_const]

private theorem powerset_map {ι : Type} (v : ι → ℂ) (s : Multiset ι) :
    (s.map v).powerset = s.powerset.map (Multiset.map v) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [Multiset.powerset_cons, Multiset.map_add, Multiset.map_map, ih]

/-- The `2 ^ s.card` subsets of the labelled index set are equiprobable. -/
theorem represents_bag {ι : Type} (s : Finset ι) (v : ι → ℂ) :
    Represents (bag s v) (fun t : ↥s.powerset => ∑ i ∈ t.val, v i) := by
  let g : Finset ι → ℂ := fun t => ∑ i ∈ t, v i
  change Finset.univ.val.map (g ∘ Subtype.val : ↥s.powerset → ℂ) = _
  rw [Finset.univ_eq_attach, Finset.attach_val, ← Multiset.map_map,
    Multiset.attach_map_val, outcomes, bag, powerset_map, Multiset.map_map]
  simp only [Finset.powerset, Multiset.map_pmap, g, Finset.sum_mk]
  exact Multiset.pmap_eq_map _ _ _ _

theorem unif_prod (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ω'] :
    (unif Ω).prod (unif Ω') = unif (Ω × Ω') := by
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.prod_apply_singleton]
  simp only [unif, uniformOn_univ, Measure.count_singleton, Fintype.card_prod,
    Nat.cast_mul, one_div]
  rw [ENNReal.mul_inv (by simp) (by simp)]

end FairSum
end
end UniformCount
