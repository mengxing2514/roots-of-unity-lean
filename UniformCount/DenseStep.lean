import UniformCount.DenseTensor
import UniformCount.DenseAxis
import UnityRelations.CyclotomicSlice

/-! Appending a new prime. The missing constant component is measured
by an average. Nonconstant components are measured by first differences
from the mean of the earlier coordinates. -/

noncomputable section
namespace UniformCount.Dense

open scoped Classical
open Finset Unity.CyclotomicSlice

variable {ι A B C : Type} [Fintype ι] {p : ℕ} [NeZero p]

def row (x : Fin p × ι → ℤ) (i : Fin p) : ι → ℤ := fun j => x (i, j)

def firstBundle (b : A → ι → ℝ) (c : B → ι → ℝ) :
    (Fin p × A) ⊕ B → (Fin p × ι) → ℝ
  | .inl t => tensor (atAxis t.1) (b t.2)
  | .inr j => tensor (averageAxis p) (c j)

def secondBundle (w : C → Fin p → ℝ) (c : B → ι → ℝ)
    (u : C × B) : Fin p × ι → ℝ := tensor (w u.1) (c u.2)

theorem separates_prime {v : ι → ℂ} {a : Fin p × ι → ℂ}
    {b : A → ι → ℝ} {c : B → ι → ℝ}
    (hb : Separates v b) (hc : Detects v c)
    (he : ∀ x, evalZ a x = 0 ↔ ∀ i j, evalZ v (row x i) = evalZ v (row x j)) :
    Separates a (firstBundle b c) := by
  intro x hx hne
  have hall := (he x).mp hx
  by_cases h : evalZ v (row x 0) = 0
  · obtain ⟨i, hi⟩ : ∃ i, row x i ≠ 0 := by
      by_contra! h
      apply hne
      funext z
      exact congrFun (h z.1) z.2
    obtain ⟨j, hj⟩ := hb (row x i) ((hall i 0).trans h) hi
    exact ⟨.inl (i, j), by rw [firstBundle, readZ_atAxis]; exact hj⟩
  · obtain ⟨j, hj⟩ := hc.2 (row x 0) h
    refine ⟨.inr j, ?_⟩
    rw [firstBundle, readZ_tensor]
    change 1 ≤ |∑ i, averageAxis p i * readZ (c j) (row x i)|
    simp_rw [fun i => hc.eq (hall i 0) j]
    rw [← Finset.sum_mul, sum_averageAxis, one_mul]
    exact hj

theorem detects_prime {v : ι → ℂ} {a : Fin p × ι → ℂ}
    {c : B → ι → ℝ} {w : C → Fin p → ℝ}
    (hc : Detects v c) (hw₀ : ∀ j, (∑ i, w j i) = 0)
    (hw : ∀ (f : Fin p → ℝ) (i : Fin p), (∀ k : Fin p, k < i → f k = f 0) →
        f i ≠ f 0 → ∃ j, (∑ k, w j k * f k) = f i - f 0)
    (he : ∀ x, evalZ a x = 0 ↔ ∀ i j, evalZ v (row x i) = evalZ v (row x j)) :
    Detects a (secondBundle w c) := by
  constructor
  · intro x hx u
    rw [secondBundle, readZ_tensor]
    change (∑ i, w u.1 i * readZ (c u.2) (row x i)) = 0
    have hall := (he x).mp hx
    simp_rw [fun i => hc.eq (hall i 0) u.2]
    rw [← Finset.sum_mul, hw₀, zero_mul]
  · intro x hx
    let T := univ.filter fun i : Fin p => evalZ v (row x i) ≠ evalZ v (row x 0)
    have hne : T.Nonempty := by
      by_contra h
      have h0 (i : Fin p) : evalZ v (row x i) = evalZ v (row x 0) := by
        by_contra hh
        exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hh⟩⟩
      exact hx ((he x).mpr fun i j => (h0 i).trans (h0 j).symm)
    let i := T.min' hne
    obtain ⟨j,hj⟩ := hc.ne (mem_filter.mp (T.min'_mem hne)).2
    let f : Fin p → ℝ := fun k => readZ (c j) (row x k)
    have hdiff : f i ≠ f 0 := by
      intro h
      change 1 ≤ |f i - f 0| at hj
      rw [h, sub_self, abs_zero] at hj
      exact not_lt_of_ge hj zero_lt_one
    have hi (k : Fin p) (hk : k < i) : f k = f 0 := by
      apply hc.eq _ j
      by_contra h
      exact (not_le.mpr hk) (T.min'_le k (mem_filter.mpr ⟨mem_univ k, h⟩))
    obtain ⟨r, hr⟩ := hw f i hi hdiff
    refine ⟨(r, j), ?_⟩
    rw [secondBundle, readZ_tensor]
    change 1 ≤ |∑ k, w r k * f k|
    rw [hr]
    exact hj

theorem length_firstBundle [Fintype A] [Fintype B] (b : A → ι → ℝ) (c : B → ι → ℝ) :
    ∑ k, length (firstBundle (p := p) b c k) =
      (p : ℝ) * (∑ j, length (b j)) + (∑ j, length (c j)) / Real.sqrt p := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [firstBundle, length_tensor, length_atAxis, one_mul, length_averageAxis,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm (Real.sqrt p)⁻¹]

omit [NeZero p] in
theorem length_secondBundle [Fintype C] [Fintype B] (w : C → Fin p → ℝ) (c : B → ι → ℝ) :
    ∑ u, length (secondBundle w c u) =
      (∑ r, length (w r)) * (∑ j, length (c j)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [secondBundle, length_tensor, Finset.mul_sum]

theorem prime_product {v : ι → ℂ} {a : Fin p × ι → ℂ} {s t : ℝ} (hp : 2 ≤ p)
    (hv : HasSensors v s t)
    (he : ∀ x, evalZ a x = 0 ↔ ∀ i j, evalZ v (row x i) = evalZ v (row x j)) :
    HasSensors a (p * s + t / Real.sqrt p) (p * gain p * t) := by
  obtain ⟨A, B, fA, fB, b, c, hb, hc, hs, ht⟩ := hv
  obtain ⟨C, fC, w, hw, hw₀, hw₁⟩ := axis_exists p hp
  refine ⟨(Fin p × A) ⊕ B, C × B, inferInstance, inferInstance, firstBundle b c,
    secondBundle w c, separates_prime hb hc he, detects_prime hc hw₀ hw₁ he, ?_, ?_⟩
  · rw [length_firstBundle]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p))
      (div_le_div_of_nonneg_right ht (Real.sqrt_nonneg _))
  · rw [length_secondBundle]
    exact mul_le_mul hw ht (Finset.sum_nonneg fun _ _ => length_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)

theorem root_step (n p : ℕ) [Fintype (R n)] [Fintype (R (n * p))]
    (hn : 0 < n) (hp : Nat.Prime p) (hd : ¬ p ∣ n) (s t : ℝ)
    (h : HasSensors (fun z : R n => z.val) s t) :
    HasSensors (fun z : R (n * p) => z.val)
      (p * s + t / Real.sqrt p) (p * gain p * t) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let S := slice hn hp
  apply HasSensors.transfer S.e
  apply prime_product hp.two_le h
  intro x
  let y (i : Fin p) := evalZ (fun z : R n => z.val) (row x i)
  have hy (i : Fin p) : y i ∈ Unity.CyclotomicSlice.B n := by
    refine Subfield.sum_mem _ fun z _ => ?_
    exact Subfield.mul_mem _ (Subfield.intCast_mem _ _) (mem_B hn z)
  have he : evalZ ((fun z : R (n * p) => z.val) ∘ S.e) x = ∑ i, S.u i * y i := by
    rw [evalZ, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, S.coe_e, y, evalZ, row, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  exact S.sum_coprime hd y hy

end UniformCount.Dense
