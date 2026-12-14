module

public import UnityRelations.ProbeMapPair
public import UnityRelations.ProbeMapCount
import Mathlib.Tactic.Ring

/-!
# Adding one prime to the probe

For each digit we first collect its coefficients with the residual
roots attached. The kernel description of a cyclotomic slice turns
vanishing of the original sum into equality of these digit totals.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Unity.CyclotomicSlice Unity.WeightedField Unity.FieldAxes Finset
open scoped Classical

variable {d p : ℕ} {Ω I ι : Type} [Fintype ι]

def digit (S : Slice d p) (z : ℂ) : Fin p := (address S z).1
def tail (S : Slice d p) (z : ℂ) : ℂ := (address S z).2

theorem tail_root (S : Slice d p) (z : ℂ) : tail S z ^ d = 1 := (address S z).2.property

def total (S : Slice d p) (a y : ι → ℂ) (b : Fin p) : ℂ :=
  ∑ i, if digit S (y i) = b then a i * tail S (y i) else 0

theorem total_spec (S : Slice d p) (a y : ι → ℂ) (hy : ∀ i, y i ^ (d * p) = 1) :
    (∑ b, S.u b * total S a y b) = ∑ i, a i * y i := by
  simp only [total, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), mul_left_comm]
  exact congrArg (fun z => a i * z) (address_spec S (hy i))

theorem total_iff {E : IntermediateField ℚ ℂ} (hE : Fresh E (d*p)) (hd : 0 < d)
    (hp : p.Prime) (hc : d.Coprime p) (S : Slice d p)
    (a y : ι → ℂ) (ha : ∀ i, a i ∈ E) (hy : ∀ i, y i ^ (d * p) = 1) :
    (∑ i, a i * y i) = 0 ↔ ∀ b c, total S a y b = total S a y c := by
  rw [← total_spec S a y hy]
  apply hE hd hp (dvd_refl _) (hp.coprime_iff_not_dvd.mp hc.symm) S
  intro b
  apply (K E d).sum_mem
  intro i _
  split
  · exact (K E d).mul_mem (le_K E d (ha i)) (F_le_K E d (mem_F (tail_root S _)))
  · exact (K E d).zero_mem

def adjust (S : Slice d p) (a y : ι → ℂ) (t b : Fin p) (i : ι) : ℂ :=
  a i * (contrast t (digit S (y i)) b : ℂ)

omit [Fintype ι] in
theorem adjust_mem {E : IntermediateField ℚ ℂ} (S : Slice d p)
    (a y : ι → ℂ) (ha : ∀ i, a i ∈ E) (t b : Fin p) (i : ι) :
    adjust S a y t b i ∈ E :=
  E.mul_mem (ha i) (E.intCast_mem _)

theorem adjust_total (S : Slice d p) (a y : ι → ℂ) (t b : Fin p) :
    (∑ i, adjust S a y t b i * tail S (y i)) =
      if b < t - b then total S a y b - total S a y (t - b) else 0 := by
  by_cases h : b < t - b
  · rw [ite_eq_left h, total, total, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold adjust contrast
    split_ifs <;> norm_num
  · simp [adjust, contrast, h]

/-- Combine the new signed pair coordinates with the residual ones. -/
def step (S : Slice d p) (T : Ω → ℂ → I → ℤ) (ω : Fin p × Ω) (z : ℂ)
    (i : Fin p × I) : ℤ :=
  contrast ω.1 (digit S z) i.1 * T ω.2 (tail S z) i.2

theorem step_eval (S : Slice d p) (T : Ω → ℂ → I → ℤ) (a y : ι → ℂ)
    (t b : Fin p) (ω : Ω) (j : I) :
    (∑ i, a i * (step S T (t,ω) (y i) (b,j) : ℂ)) =
      ∑ i, adjust S a y t b i * (T ω (tail S (y i)) j : ℂ) := by
  simp only [step, adjust, Int.cast_mul, mul_assoc]

variable [Fintype Ω] [Fintype I]

theorem step_bound [NeZero p] (S : Slice d p) {T : Ω → ℂ → I → ℤ} (hT : Sparse d T)
    (ω : Fin p × Ω) (z : ℂ) : ∑ i, (step S T ω z i).natAbs ≤ 1 := by
  simp only [Fintype.sum_prod_type, step, Int.natAbs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  exact (Nat.mul_le_mul (contrast_bound ω.1 _) (hT.size ω.2 _ (tail_root S z))).trans
    (by norm_num)

end Unity.ProbeMap
end
