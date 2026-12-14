module

public import UnityRelations.SampledRankDefs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Empirical Gram matrices

Each directional error is estimated with a quarter of the squared
norm of the input plus the squared norm of the error applied to it.
This estimate can then be summed on an orthonormal family.
-/
noncomputable section
namespace Unity.SampledRank
open Finset
open scoped ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def sqNorm (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

def frob (D : ι → ι → ℂ) : ℝ := ∑ i, sqNorm (D i)

def evaluate (v x : ι → ℂ) : ℂ := ∑ i, v i * x i

def act (D : ι → ι → ℂ) (x : ι → ℂ) : ι → ℂ := fun i => evaluate (D i) x

def form (D : ι → ι → ℂ) (x : ι → ℂ) : ℂ := ∑ i, star (x i) * act D x i

def gram (w : ℝ) (R : κ → ι → ℂ) (i j : ι) : ℂ :=
  (w : ℂ) * ∑ a, star (R a i) * R a j

def energy (w : ℝ) (R : κ → ι → ℂ) (x : ι → ℂ) : ℝ :=
  w * ∑ a, ‖evaluate (R a) x‖^2

theorem sqNorm_nonneg (x : ι → ℂ) : 0 ≤ sqNorm x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem frob_nonneg (D : ι → ι → ℂ) : 0 ≤ frob D :=
  sum_nonneg fun _ _ => sqNorm_nonneg _

theorem star_sq (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem form_gram (w : ℝ) (R : κ → ι → ℂ) (x : ι → ℂ) :
    form (gram w R) x = (energy w R x : ℂ) := by
  have hact (i : ι) : act (gram w R) x i =
      (w : ℂ) * ∑ a, star (R a i) * evaluate (R a) x := by
    simp only [act,evaluate,gram,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  unfold form energy
  simp only [hact,mul_sum,Complex.ofReal_mul,Complex.ofReal_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← star_sq]
  have hbar : star (evaluate (R a) x) = ∑ i, star (x i) * star (R a i) := by
    simp only [evaluate,star_sum,star_mul]
  rw [hbar,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem form_abs (D : ι → ι → ℂ) (x : ι → ℂ) :
    |(form D x).re| ≤ sqNorm x / 4 + sqNorm (act D x) := by
  rw [form,Complex.re_sum,sqNorm,sqNorm,sum_div,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]
  nlinarith only [sq_nonneg (‖x i‖/2 - ‖act D x i‖)]

variable [DecidableEq ι]

def err (w : ℝ) (R : κ → ι → ℂ) (i j : ι) : ℂ :=
  gram w R i j - if i = j then 1 else 0

theorem form_err (w : ℝ) (R : κ → ι → ℂ) (x : ι → ℂ) :
    (form (err w R) x).re = energy w R x - sqNorm x := by
  have he (i : ι) : act (err w R) x i = act (gram w R) x i - x i := by
    simp [err,act,evaluate,sub_mul,sum_sub_distrib]
  have hh : form (err w R) x = form (gram w R) x - (sqNorm x : ℂ) := by
    simp only [form,he,mul_sub,sum_sub_distrib,star_sq,sqNorm,Complex.ofReal_sum]
  rw [hh,form_gram,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]

theorem energy_bounds (w : ℝ) (R : κ → ι → ℂ) (x : ι → ℂ) :
    3/4 * sqNorm x - sqNorm (act (err w R) x) ≤ energy w R x ∧
    energy w R x ≤ 5/4 * sqNorm x + sqNorm (act (err w R) x) := by
  have hh := form_abs (err w R) x
  rw [form_err,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

end Unity.SampledRank
end
