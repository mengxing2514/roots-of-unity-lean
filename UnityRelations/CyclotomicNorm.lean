module

public import UnityRelations.CyclotomicRank
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! The normalized mean squared size of a nonzero integral cyclotomic
sublattice vector is at least one. We take the norm via the integer
resultant with the monic cyclotomic polynomial. -/

namespace Unity.CyclotomicNorm

open Finset Real Polynomial
open scoped Classical BigOperators
noncomputable section

def read (f : ℤ[X]) (z : ℂ) : ℂ := f.eval₂ (Int.castRingHom ℂ) z

theorem read_ne_zero {N : ℕ} (hN : 0 < N) {z w : ℂ}
    (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w N)
    {f : ℤ[X]} (hf : read f z ≠ 0) : read f w ≠ 0 := by
  intro h
  let F := f.map (Int.castRingHom ℚ)
  have he (x : ℂ) : (Polynomial.aeval x F : ℂ) = read f x := by
    rw [aeval_def,read,show F = _ from rfl,eval₂_map]
    exact congrArg (fun φ : ℤ →+* ℂ => eval₂ φ x f) (Subsingleton.elim _ _)
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ w (show (Polynomial.aeval w F : ℂ) = 0 from (he w).trans h)
  rw [← cyclotomic_eq_minpoly_rat hw hN, cyclotomic_eq_minpoly_rat hz hN] at hg
  have hv : (Polynomial.aeval z (minpoly ℚ z) : ℂ) = 0 := minpoly.aeval ℚ z
  apply hf
  rw [← he z, hg, map_mul, hv, zero_mul]

theorem prod_read {N : ℕ} (hN : 0 < N) (f : ℤ[X]) :
    (∏ z ∈ primitiveRoots N ℂ, read f z) = ((resultant (cyclotomic N ℤ) f : ℤ) : ℂ) := by
  have : NeZero (N : ℂ) := ⟨by exact_mod_cast hN.ne'⟩
  let φ := Int.castRingHom ℂ
  have hφ : Function.Injective φ := Int.cast_injective
  have h := resultant_eq_prod_eval ((cyclotomic N ℤ).map φ) (f.map φ) f.natDegree
    natDegree_map_le (IsAlgClosed.splits _)
  rw [resultant_map_map, natDegree_map_eq_of_injective hφ] at h
  have he : (cyclotomic N ℤ).map φ = cyclotomic N ℂ := map_cyclotomic_int N ℂ
  rw [he, (cyclotomic.monic N ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val] at h
  simpa only [read, φ, Int.coe_castRingHom, eval_map, ← prod_eq_multiset_prod] using h.symm

private theorem prod_rpow_eq {I : Type*} (S : Finset I) (g : I → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, 0 ≤ g i) :
    ∏ i ∈ S, g i ^ c = (∏ i ∈ S, g i) ^ c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, ih (fun j hj => h j (mem_insert_of_mem hj))]
    exact (Real.mul_rpow (h i (mem_insert_self _ _))
      (prod_nonneg fun j hj => h j (mem_insert_of_mem hj))).symm

theorem one_le_mean_sq {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : IsPrimitiveRoot z N) {f : ℤ[X]} (hf : read f z ≠ 0) :
    1 ≤ ((primitiveRoots N ℂ).card : ℝ)⁻¹ *
      ∑ w ∈ primitiveRoots N ℂ, ‖read f w‖ ^ 2 := by
  let S := primitiveRoots N ℂ
  have hS : S.Nonempty := ⟨z,(mem_primitiveRoots hN).mpr hz⟩
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hprod : (1 : ℝ) ≤ ∏ w ∈ S, ‖read f w‖ := by
    let R := resultant (cyclotomic N ℤ) f
    have hr : R ≠ 0 := by
      intro hr
      have H := prod_read hN f
      change (∏ w ∈ S, read f w) = (R : ℂ) at H
      rw [hr,Int.cast_zero] at H
      exact (prod_ne_zero_iff.mpr
        (fun w hw => read_ne_zero hN hz ((mem_primitiveRoots hN).mp hw) hf)) H
    have hr' : (1 : ℝ) ≤ |(R : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    rw [← norm_prod, show (∏ w ∈ S, read f w) = (R : ℂ) from prod_read hN f, Complex.norm_intCast]
    exact hr'
  have hg := geom_mean_le_arith_mean_weighted S (fun _ => (S.card : ℝ)⁻¹)
    (fun w => ‖read f w‖ ^ 2)
    (fun _ _ => inv_nonneg.mpr hp.le)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne'])
    (fun _ _ => sq_nonneg _)
  rw [← mul_sum] at hg
  refine (show (1 : ℝ) ≤ ∏ w ∈ S, (‖read f w‖ ^ 2 : ℝ) ^ ((S.card : ℝ)⁻¹) from ?_).trans hg
  rw [prod_rpow_eq _ _ _ (fun _ _ => sq_nonneg _),prod_pow]
  exact Real.one_le_rpow (one_le_pow₀ hprod) (inv_nonneg.mpr hp.le)

end
end Unity.CyclotomicNorm
