module

public import UnityRelations.HeavyRowsDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite restrictions and summability of the anchored row products. -/
noncomputable section
namespace Unity.HeavyRows

open Finset Filter
open scoped Classical

variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {d p q l : ℕ}
theorem Normal.pow_summable (hf : Normal f) (hp : 0 < p) :
    Summable fun x => f x ^ p :=
  Summable.of_nonneg_of_le (fun x => pow_nonneg (hf.nonneg x) p)
    (fun x => pow_le_of_le_one (hf.nonneg x) (hf.le_one x) hp.ne') hf.summable

theorem Normal.moment_summable (hf : Normal f) (hp : 0 < p) :
    Summable fun x => if x = 0 then 0 else f x ^ p := by
  refine Summable.of_nonneg_of_le ?_ ?_ (hf.pow_summable hp)
  · intro x
    split
    · exact le_rfl
    · exact pow_nonneg (hf.nonneg _) _
  · intro x
    split
    · exact pow_nonneg (hf.nonneg _) _
    · exact le_rfl

theorem moment_nonneg (hf : Normal f) (p : ℕ) : 0 ≤ moment f p := by
  refine tsum_nonneg fun x => ?_
  split
  · exact le_rfl
  · exact pow_nonneg (hf.nonneg _) _

theorem Normal.full (hf : Normal f) (hp : 0 < p) :
    ∑' x, f x ^ p = 1 + moment f p := by
  simpa only [hf.one, one_pow, moment] using (hf.pow_summable hp).tsum_eq_add_tsum_ite 0

theorem Normal.sum_off (hf : Normal f) (hp : 0 < p)
    {ι : Type*} (s : Finset ι) (g : ι → G) (hg : Function.Injective g)
    (h0 : ∀ i ∈ s, g i ≠ 0) :
    ∑ i ∈ s, f (g i) ^ p ≤ moment f p := by
  have h := (hf.moment_summable hp).sum_le_tsum (s.image g) (fun x _ => by
    split
    · exact le_rfl
    · exact pow_nonneg (hf.nonneg _) _)
  rw [sum_image hg.injOn] at h
  exact le_trans (sum_le_sum fun i hi => by rw [ite_eq_right (h0 i hi)]) h

theorem Normal.sum_all (hf : Normal f) (hp : 0 < p)
    {ι : Type*} (s : Finset ι) (g : ι → G) (hg : Function.Injective g) :
    ∑ i ∈ s, f (g i) ^ p ≤ 1 + moment f p := by
  have h := (hf.pow_summable hp).sum_le_tsum (s.image g) fun x _ => pow_nonneg (hf.nonneg x) _
  rw [sum_image hg.injOn, hf.full hp] at h
  exact h

/-- Restricting a product sum to arbitrary finite sets of tuples can only
decrease the bound obtained by independent choices of all entries. -/
theorem sum_product_le {ι : Type*} (s : Finset (Fin l → ι)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {M : ℝ} (hM : ∀ t : Finset ι, ∑ i ∈ t, w i ≤ M) :
    ∑ y ∈ s, ∏ j, w (y j) ≤ M ^ l := by
  let t := fun j => s.image (fun y => y j)
  have hsub : s ⊆ Fintype.piFinset t := by
    intro y hy
    exact Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hy
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun y _ _ => prod_nonneg fun _ _ => hw _)).trans ?_
  rw [← prod_univ_sum t (fun _ => w)]
  calc
    _ ≤ ∏ _ : Fin l, M := prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => hw _)
      (fun j _ => hM (t j))
    _ = _ := by simp

@[simp] theorem labels_zero (y : Fin d → G) : labels y 0 = 0 := rfl

@[simp] theorem labels_succ (y : Fin d → G) (i : Fin d) : labels y i.succ = y i :=
  Fin.cons_succ _ _ _

theorem product_eq (f : G → ℝ) (y : Fin d → G) (x : G) :
    ∏ j, f (x - labels y j) = f x * ∏ i, f (x - y i) := by
  rw [Fin.prod_univ_succ]
  simp only [labels_zero, sub_zero, labels_succ]

theorem product_summable (hf : Normal f) (y : Fin d → G) :
    Summable fun x => ∏ j, f (x - labels y j) := by
  refine Summable.of_nonneg_of_le (fun x => prod_nonneg fun j _ => hf.nonneg _) ?_ hf.summable
  intro x
  rw [product_eq]
  exact mul_le_of_le_one_right (hf.nonneg x)
    (prod_le_one₀ (fun i _ => hf.nonneg _) fun i _ => hf.le_one _)

theorem R_nonneg (hf : Normal f) (y : Fin d → G) : 0 ≤ R f y :=
  tsum_nonneg fun _ => prod_nonneg fun _ _ => hf.nonneg _

theorem R_zero (hf : Normal f) (d : ℕ) :
    R f (0 : Fin d → G) = 1 + moment f (d + 1) := by
  rw [← hf.full (Nat.succ_pos d)]
  apply tsum_congr
  intro x
  rw [product_eq]
  simp [pow_succ']

theorem R_summable (hf : Normal f) (d : ℕ) : Summable (R f (d := d)) := by
  let K (y : Fin d → G) (x : G) := ∏ j, f (x - labels y j)
  have hs (y : Fin d → G) : Summable (K y) := product_summable hf y
  let M := ∑' x, f x
  refine summable_of_sum_le (c := ∑' x, f x * M ^ d) (R_nonneg hf) ?_
  intro s
  change (∑ y ∈ s, ∑' x, K y x) ≤ _
  rw [← Summable.tsum_finsetSum (f := K) (fun y _ => hs y)]
  apply Summable.tsum_le_tsum _ (summable_sum (fun y _ => hs y)) (hf.summable.mul_right _)
  intro x
  simp only [K, product_eq, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hf.nonneg x)
  refine sum_product_le s (fun z => f (x - z)) (fun _ => hf.nonneg _) ?_
  intro t
  have h := hf.summable.sum_le_tsum (t.image (Equiv.subLeft x)) fun a _ => hf.nonneg a
  rw [sum_image (Equiv.subLeft x).injective.injOn] at h
  exact h

/-- A summable nonnegative function has summable positive integral powers. -/
theorem powers_summable {ι : Type*} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (hs : Summable g)
    (hp : 0 < p) : Summable fun i => g i ^ p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hg i) _) ?_
    (hs.mul_left ((∑' i, g i) ^ r))
  intro i
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hg i) (hs.le_tsum i (fun j _ => hg j)) r) (hg i)

theorem R_pow_summable (hf : Normal f) (d : ℕ) (hp : 0 < p) :
    Summable (fun y : Fin d → G => R f y ^ p) :=
  powers_summable (R_nonneg hf) (R_summable hf d) hp

theorem sparse_summable (hf : Normal f) (d : ℕ) (hp : 0 < p) :
    Summable (fun y : Fin d → G => if Sparse y then R f y ^ p else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (R_pow_summable hf d hp)
  · intro y
    split
    · exact pow_nonneg (R_nonneg hf _) _
    · exact le_rfl
  · intro y
    split
    · exact le_rfl
    · exact pow_nonneg (R_nonneg hf _) _

theorem sparse_nonneg (hf : Normal f) (d p : ℕ) : 0 ≤ sparse f d p := by
  refine tsum_nonneg fun y => ?_
  split
  · exact pow_nonneg (R_nonneg hf _) _
  · exact le_rfl

end Unity.HeavyRows
end
