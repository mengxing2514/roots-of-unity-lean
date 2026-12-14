module

public import UnityRelations.EntropyGainDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Elementary finite entropy identities, including the law of a difference
and the Gibbs bound for a subprobability comparison. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

variable {α β : Type*} {S : Finset α} {p : α → ℝ}

theorem Law.nonempty (h : Law S p) : S.Nonempty := by
  by_contra! hh
  simpa [hh] using h.total

theorem Law.mass_le (h : Law S p) {A : Finset α} (ha : A ⊆ S) :
    ∑ x ∈ A, p x ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg ha (fun x hx _ => (h.pos x hx).le)).trans_eq h.total

theorem Law.prod {T : Finset β} {q : β → ℝ} (h : Law S p) (k : Law T q) :
    Law (S ×ˢ T) (fun a => p a.1 * q a.2) where
  pos a ha := mul_pos (h.pos a.1 (mem_product.mp ha).1) (k.pos a.2 (mem_product.mp ha).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum, k.total, mul_one, h.total]

theorem Law.mean_const (h : Law S p) (c : ℝ) : mean S p (fun _ => c) = c := by
  rw [mean, ← sum_mul, h.total, one_mul]

theorem Law.mean_sub (h : Law S p) (f : α → ℝ) :
    mean S p (fun x => f x - mean S p f) = 0 := by
  simp only [mean, mul_sub, sum_sub_distrib]
  rw [← sum_mul, h.total, one_mul, sub_self]

theorem Law.mean_nonneg (h : Law S p) {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ mean S p f :=
  sum_nonneg fun x hx => mul_nonneg (h.pos x hx).le (hf x hx)

/-- The entropy of a law is bounded by its cross entropy against any
positive subprobability on the support. -/
theorem Law.cross_entropy (h : Law S p) (q : α → ℝ) (hp : ∀ x ∈ S, 0 < q x)
    (ht : (∑ x ∈ S, q x) ≤ 1) :
    entropy S p ≤ mean S p (fun x => -Real.log (q x)) := by
  rw [entropy, mean, mean, ← sub_nonpos, ← sum_sub_distrib]
  have aux : ∀ x ∈ S, p x * -Real.log (p x) - p x * -Real.log (q x) ≤ q x - p x := by
    intro x hx
    have hpx := h.pos x hx
    have hqx := hp x hx
    have hi := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hqx hpx)) hpx.le
    rw [Real.log_div hqx.ne' hpx.ne', mul_sub (p x) (_ / _) 1,
      mul_div_cancel₀ _ hpx.ne'] at hi
    linarith
  refine (sum_le_sum aux).trans ?_
  rw [sum_sub_distrib, h.total]
  exact sub_nonpos.mpr ht

theorem Law.gibbs (h : Law S p) (f : α → ℝ) (B r : ℝ)
    (hm : (∑ x ∈ S, Real.exp (-r * f x)) ≤ Real.exp B) :
    entropy S p ≤ B + r * mean S p f := by
  have hq : (∑ x ∈ S, Real.exp (-r * f x - B)) ≤ 1 := by
    simp only [Real.exp_sub, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hm
  refine (h.cross_entropy (fun x => Real.exp (-r * f x - B))
    (fun _ _ => Real.exp_pos _) hq).trans_eq ?_
  simp only [mean, Real.log_exp]
  calc
    _ = ∑ x ∈ S, (p x * B + r * (p x * f x)) := by
      exact sum_congr rfl (fun x _ => by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, h.total, one_mul]

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {w : G → ℝ}

/-- Integration against the difference law agrees with integration on pairs. -/
theorem mean_difference (A : Finset G) (w f : G → ℝ) :
    mean (A - A) (difference A w) f =
      mean (A ×ˢ A) (fun a => w a.1 * w a.2) (fun a => f (a.1 - a.2)) := by
  unfold mean difference
  simp_rw [sum_mul]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (s := A ×ˢ A) (t := A - A) (g := fun a => a.1 - a.2)
    (fun a ha => sub_mem_sub (mem_product.mp ha).1 (mem_product.mp ha).2)
    (fun a => w a.1 * w a.2 * f (a.1 - a.2)))
  refine sum_congr rfl (fun z _ => sum_congr rfl (fun a ha => ?_))
  rw [(mem_filter.mp ha).2]

theorem Law.difference (h : Law A w) :
    Law (A - A) (Unity.EntropyGain.difference A w) where
  pos z hz := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
    apply sum_pos
    · intro a ha
      exact (h.prod h).pos a (mem_filter.mp ha).1
    · exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
  total := by
    exact (sum_fiberwise_of_maps_to
      (s := A ×ˢ A) (t := A - A) (g := fun a => a.1 - a.2)
      (fun a ha => sub_mem_sub (mem_product.mp ha).1 (mem_product.mp ha).2)
      (fun a => w a.1 * w a.2)).trans (h.prod h).total

/-- Conditioning on the subtracted variable cannot increase entropy. -/
theorem Law.doubling_nonneg (h : Law A w) : 0 ≤ doubling A w := by
  let d := Unity.EntropyGain.difference A w
  have step (y : G) (hy : y ∈ A) :
      entropy A w ≤ mean A w (fun x => -Real.log (d (x - y))) := by
    refine h.cross_entropy (fun x => d (x - y))
      (fun x hx => h.difference.pos _ (sub_mem_sub hx hy)) ?_
    have ht : (A.image fun x => x - y) ⊆ A - A := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact sub_mem_sub ha hy
    have hle := h.difference.mass_le ht
    rw [sum_image (fun _ _ _ _ he => sub_left_inj.mp he)] at hle
    exact hle
  rw [doubling, sub_nonneg, diffEntropy]
  conv_rhs => unfold entropy
  rw [mean_difference]
  calc
    entropy A w = ∑ y ∈ A, w y * entropy A w := (h.mean_const _).symm
    _ ≤ ∑ y ∈ A, w y * mean A w (fun x => -Real.log (d (x - y))) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (step y hy) (h.pos y hy).le
    _ = _ := by
      conv_rhs => unfold mean
      rw [sum_product_right]
      refine sum_congr rfl (fun y _ => ?_)
      rw [mean, mul_sum]
      exact sum_congr rfl fun x _ => by dsimp [d]; ring

theorem Law.mean_difference_le (h : Law A w) (sym : Symmetric A)
    (even : ∀ x, w (-x) = w x) {ℓ : G → ℝ} (hs : Energy ℓ) :
    mean (A - A) (Unity.EntropyGain.difference A w) ℓ ≤ 2 * mean A w ℓ := by
  rw [mean_difference, mean, sum_product]
  calc
    _ ≤ ∑ x ∈ A, ∑ y ∈ A, w x * w y * (ℓ x + ℓ y) := by
      refine sum_le_sum fun x hx => ?_
      have rev : (∑ y ∈ A, w x * w y * ℓ (x + y)) =
          ∑ y ∈ A, w x * w y * ℓ (x - y) := by
        refine sum_bij' (fun y _ => -y) (fun y _ => -y) sym sym
          (fun y _ => neg_neg y) (fun y _ => neg_neg y) ?_
        intro y _
        simp [even]
      have both : (∑ y ∈ A, w x * w y * ℓ (x-y)) + (∑ y ∈ A, w x * w y * ℓ (x+y)) ≤
          2 * (∑ y ∈ A, w x * w y * (ℓ x + ℓ y)) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_le_sum fun y hy => ?_
        rw [← mul_add, mul_left_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hs.correlation x y) (mul_pos (h.pos x hx) (h.pos y hy)).le
      rw [rev] at both
      linarith only [both]
    _ = ∑ x ∈ A, (w x * ℓ x + w x * mean A w ℓ) := by
      refine sum_congr rfl (fun x _ => ?_)
      calc
        _ = ∑ y ∈ A, ((w x * ℓ x) * w y + w x * (w y * ℓ y)) :=
          sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.total, mul_one, mean]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, h.total, one_mul, mean, two_mul]

end Unity.EntropyGain
