import UniformCount.DenseDefs

/-! Real measurements on a product of two finite sets. -/

noncomputable section
namespace UniformCount.Dense

open scoped Classical
open Finset

variable {ι κ α : Type} [Fintype ι] [Fintype κ]

theorem length_nonneg (b : ι → ℝ) : 0 ≤ length b := Real.sqrt_nonneg _

theorem evalZ_sub (v : ι → ℂ) (x y : ι → ℤ) :
    evalZ v (x - y) = evalZ v x - evalZ v y := by
  simp [evalZ, sub_mul, sum_sub_distrib]

theorem readZ_sub (b : ι → ℝ) (x y : ι → ℤ) :
    readZ b (x - y) = readZ b x - readZ b y := by
  simp [readZ, sub_mul, sum_sub_distrib]

theorem Detects.eq {v : ι → ℂ} {c : α → ι → ℝ} (h : Detects v c)
    {x y : ι → ℤ} (hxy : evalZ v x = evalZ v y) (j : α) :
    readZ (c j) x = readZ (c j) y := by
  apply sub_eq_zero.mp
  rw [← readZ_sub]
  exact h.1 (x-y) (by rw [evalZ_sub, hxy, sub_self]) j

theorem Detects.ne {v : ι → ℂ} {c : α → ι → ℝ} (h : Detects v c)
    {x y : ι → ℤ} (hxy : evalZ v x ≠ evalZ v y) :
    ∃ j, 1 ≤ |readZ (c j) x - readZ (c j) y| := by
  obtain ⟨j, hj⟩ := h.2 (x-y) (by rw [evalZ_sub]; exact sub_ne_zero.mpr hxy)
  exact ⟨j, by rwa [readZ_sub] at hj⟩

def tensor (u : ι → ℝ) (v : κ → ℝ) (w : ι × κ) : ℝ := u w.1 * v w.2

theorem length_tensor (u : ι → ℝ) (v : κ → ℝ) :
    length (tensor u v) = length u * length v := by
  unfold length tensor
  rw [Fintype.sum_prod_type, ← Real.sqrt_mul (by positivity : 0 ≤ ∑ i, u i ^ 2),
    Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_pow _ _ _)

theorem readZ_tensor (u : ι → ℝ) (v : κ → ℝ) (x : ι × κ → ℤ) :
    readZ (tensor u v) x = ∑ i, u i * readZ v (fun k => x (i, k)) := by
  unfold readZ tensor
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

def atAxis (i j : ι) : ℝ := if j = i then 1 else 0

theorem length_atAxis (i : ι) : length (atAxis i) = 1 := by
  simp [length, atAxis, ite_pow]

theorem readZ_atAxis (i : ι) (b : κ → ℝ) (x : ι × κ → ℤ) :
    readZ (tensor (atAxis i) b) x = readZ b (fun k => x (i,k)) := by
  simp [readZ_tensor, atAxis]

def averageAxis (p : ℕ) (_ : Fin p) : ℝ := (p : ℝ)⁻¹

theorem length_averageAxis (p : ℕ) [NeZero p] :
    length (averageAxis p) = (Real.sqrt p)⁻¹ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  simp only [length, averageAxis, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, Real.sqrt_inv]

theorem sum_averageAxis (p : ℕ) [NeZero p] : ∑ i, averageAxis p i = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  simp [averageAxis, hp.ne']

theorem pullback_length (e : ι ≃ κ) (b : ι → ℝ) : length (b ∘ e.symm) = length b := by
  unfold length
  exact congrArg Real.sqrt (e.symm.sum_comp (fun i => b i ^ 2))

theorem pullback_readZ (e : ι ≃ κ) (b : ι → ℝ) (x : κ → ℤ) :
    readZ (b ∘ e.symm) x = readZ b (x ∘ e) := by
  unfold readZ
  rw [← e.sum_comp (fun k => (x k : ℝ) * (b ∘ e.symm) k)]
  simp

theorem HasSensors.transfer {s t : ℝ} {v : κ → ℂ} (e : ι ≃ κ)
    (h : HasSensors (v ∘ e) s t) : HasSensors v s t := by
  obtain ⟨A, B, instA, instB, b, c, hb, hc, hs, ht⟩ := h
  have he (x : κ → ℤ) : evalZ (v ∘ e) (x ∘ e) = evalZ v x :=
    e.sum_comp (fun k => (x k : ℂ) * v k)
  refine ⟨A, B, instA, instB, fun i => b i ∘ e.symm, fun j => c j ∘ e.symm, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx hne
    have hn : x ∘ e ≠ 0 := by
      intro hz
      exact hne (funext fun k => by simpa using congrFun hz (e.symm k))
    obtain ⟨a, ha⟩ := hb (x ∘ e) ((he x).trans hx) hn
    exact ⟨a, by rwa [pullback_readZ]⟩
  · intro x hx j
    rw [pullback_readZ]
    exact hc.1 (x ∘ e) ((he x).trans hx) j
  · intro x hx
    obtain ⟨j, hj⟩ := hc.2 (x ∘ e) (by rwa [he])
    exact ⟨j, by rwa [pullback_readZ]⟩
  · simpa only [pullback_length] using hs
  · simpa only [pullback_length] using ht

end UniformCount.Dense
