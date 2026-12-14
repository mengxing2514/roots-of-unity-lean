module

public import UnityRelations.DividedRowsEval
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# A kernel vector at every other point

The last coordinates are the displacements weighted by the nonzero
relation coefficients. The constant columns cancel the resulting
linear combination of differences of monomials.
-/

@[expose] public section
noncomputable section

namespace Unity.DividedRows
open MvPolynomial Finset Matrix

variable {α : Type*} {r u D : ℕ} {F : Finset α} {Y Z : α → Fin u → ℂ}
    {x y : α} {j k : A r u → ℕ} {B : Matrix (A r u) (Fin r) ℂ}

private theorem base_combination (h : Local F Y Z D x j k B) (c : Fin u → ℂ) :
    InSpan B (fun a => ∑ i, c i * Y x i ^ j a * Z x i ^ k a) := by
  have hh : ∀ i : Fin u, ∃ b : Fin r → ℂ, ∀ a,
      ∑ l, B a l * b l = Y x i ^ j a * Z x i ^ k a := h.base
  choose b hb using hh
  refine ⟨fun l => ∑ i, c i * b i l, ?_⟩
  intro a
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (c i), ← hb, mul_sum]
  exact sum_congr rfl fun l _ => mul_left_comm _ _ _

def displacement (Y Z : α → Fin u → ℂ) (x y : α) (c : Fin u → ℂ) (i : Var u) : ℂ :=
  c i.2 * (point Y Z y i - point Y Z x i)

private theorem displacement_ne (hinj : Set.InjOn (fun t => (Y t, Z t)) F)
    (hx : x ∈ F) (hy : y ∈ F) (hyx : y ≠ x) {c : Fin u → ℂ}
    (hc : ∀ i, c i ≠ 0) (b : Fin r → ℂ) :
    Sum.elim b (displacement Y Z x y c) ≠ 0 := by
  intro heq
  apply hyx
  apply hinj hy hx
  apply Prod.ext
  · funext i
    have hi := congrFun heq (.inr (0, i))
    simpa [displacement, point, hc i, sub_eq_zero] using hi
  · funext i
    have hi := congrFun heq (.inr (1, i))
    simpa [displacement, point, hc i, sub_eq_zero] using hi

theorem eval_divided_eq_zero (hinj : Set.InjOn (fun t => (Y t, Z t)) F)
    (hx : x ∈ F) (h : Local F Y Z D x j k B) (hy : y ∈ F) (hyx : y ≠ x) :
    eval (point Y Z y) (divided Y Z x j k B).det = 0 := by
  obtain ⟨c, hc, b, hb⟩ := h.relation y hy
  obtain ⟨b₀, hb₀⟩ := base_combination h c
  rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨_, displacement_ne hinj hx hy hyx hc (fun l => b₀ l - b l), ?_⟩
  funext a
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Pi.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  have hfirst : ∀ l, eval (point Y Z y) (divided Y Z x j k B a (.inl l)) =
      B a l := fun l => by simp [divided]
  simp only [hfirst, mul_sub, sum_sub_distrib, hb₀, hb]
  have hdis : ∀ i : Fin u,
      eval (point Y Z y) (divided Y Z x j k B a (.inr (0, i))) *
        displacement Y Z x y c (0, i) +
      eval (point Y Z y) (divided Y Z x j k B a (.inr (1, i))) *
        displacement Y Z x y c (1, i) =
      c i * Y y i ^ j a * Z y i ^ k a - c i * Y x i ^ j a * Z x i ^ k a := by
    intro i
    simpa [displacement, point] using divided_sub Y Z x j k B y a i (c i)
  rw [← sum_add_distrib]
  simp_rw [hdis, sum_sub_distrib]
  ring

end Unity.DividedRows
end
