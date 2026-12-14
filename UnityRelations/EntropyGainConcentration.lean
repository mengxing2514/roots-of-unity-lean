module

public import UnityRelations.EntropyGainLaw

/-! A finite-sample form of the weak law. Factorisation of a product of
one-coordinate test functions gives the zero covariance terms exactly.
The same calculation works on pairs of independent samples. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise Classical

namespace Unity.EntropyGain

variable {α : Type*} {S : Finset α} {p : α → ℝ} {n : ℕ}

def words (n : ℕ) (S : Finset α) : Finset (Fin n → α) :=
  Fintype.piFinset (fun _ => S)

def weight (p : α → ℝ) (x : Fin n → α) : ℝ := ∏ i, p (x i)

theorem mem_words {x : Fin n → α} : x ∈ words n S ↔ ∀ i, x i ∈ S :=
  Fintype.mem_piFinset

theorem Law.words (h : Law S p) (n : ℕ) :
    Law (Unity.EntropyGain.words n S) (weight p) where
  pos x hx := prod_pos fun i _ => h.pos (x i) (mem_words.mp hx i)
  total := by
    rw [← show (∑ a ∈ S, p a) ^ n =
        ∑ x ∈ Unity.EntropyGain.words n S, weight p x from Finset.sum_pow' S p n,
      h.total, one_pow]

def variance (S : Finset α) (p f : α → ℝ) : ℝ :=
  mean S p fun a => (f a - mean S p f) ^ 2

def Typical (n : ℕ) (δ m : ℝ) (f : α → ℝ) (x : Fin n → α) : Prop :=
  |(∑ i, f (x i)) - n * m| ≤ (n : ℝ) * δ

/-- The probability of failing the predicate. -/
def loss (S : Finset α) (p : α → ℝ) (P : α → Prop) : ℝ :=
  ∑ x ∈ S, if P x then 0 else p x

theorem Law.loss_nonneg (h : Law S p) (P : α → Prop) : 0 ≤ loss S p P := by
  apply sum_nonneg
  intro x hx
  split
  · exact le_rfl
  · exact (h.pos x hx).le

theorem Law.loss_and (h : Law S p) (P Q : α → Prop) :
    loss S p (fun x => P x ∧ Q x) ≤ loss S p P + loss S p Q := by
  unfold loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, (h.pos x hx).le]

theorem Law.filter_loss (h : Law S p) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ S.filter P, p x) + loss S p P = 1 := by
  rw [loss, sum_filter, ← sum_add_distrib]
  refine Eq.trans (sum_congr (s₂ := S) rfl ?_) h.total
  intro x hx
  by_cases hp : P x <;> simp [hp]

/-- A simple threshold bound for bad rows of a finite product. -/
theorem Law.loss_quarter (h : Law S p) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    loss S p (fun x => f x ≤ 1/4) ≤ 4 * mean S p f := by
  rw [loss, mean, mul_sum]
  refine sum_le_sum fun x hx => ?_
  by_cases ht : f x ≤ 1/4
  · simp only [ite_eq_left ht]
    exact mul_nonneg (by norm_num) (mul_nonneg (h.pos x hx).le (hf x hx))
  · simp only [ite_eq_right ht]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge ht) (h.pos x hx).le]

theorem product_loss {β : Type*} (T : Finset β) (q : β → ℝ)
    (P : α → β → Prop) :
    loss (S ×ˢ T) (fun a => p a.1 * q a.2) (fun a => P a.1 a.2) =
      mean S p (fun x => loss T q (P x)) := by
  rw [loss, sum_product, mean]
  refine sum_congr rfl fun x _ => ?_
  rw [loss, mul_sum]
  exact sum_congr rfl fun y _ => by by_cases hh : P x y <;> simp [hh]

private def spike (f : α → ℝ) (i j : Fin n) (a : α) : ℝ :=
  if j = i then f a else 1

private theorem prod_spike (f : α → ℝ) (i : Fin n) (x : Fin n → α) :
    ∏ k, spike f i k (x k) = f (x i) := by
  rw [prod_eq_single_of_mem i (mem_univ _) (fun k _ hk => by simp [spike, hk])]
  simp [spike]

private theorem coordinate_moment (h : Law S p) (f : α → ℝ)
    (hf : mean S p f = 0) (i j : Fin n) :
    (∑ x ∈ words n S, weight p x * (f (x i) * f (x j))) =
      if i = j then mean S p (fun x => (f x)^2) else 0 := by
  let g (k : Fin n) (a : α) := p a * (spike f i k a * spike f j k a)
  calc
    _ = ∑ x ∈ words n S, ∏ k, g k (x k) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g, prod_mul_distrib, prod_spike, weight]
    _ = ∏ k : Fin n, ∑ a ∈ S, g k a := Finset.sum_prod_piFinset S g
    _ = _ := by
      by_cases hij : i = j
      · subst j
        rw [prod_eq_single_of_mem i (mem_univ _) (fun k _ hk => by simp [g, spike, hk, h.total])]
        simp [g, spike, mean, pow_two]
      · rw [ite_eq_right hij]
        apply prod_eq_zero (mem_univ i)
        simpa [g, spike, hij, mean] using hf

theorem Law.centered_second_moment (h : Law S p) (f : α → ℝ) (n : ℕ) :
    (∑ x ∈ Unity.EntropyGain.words n S, weight p x *
      ((∑ i, f (x i)) - (n : ℝ) * mean S p f)^2) = (n : ℝ) * variance S p f := by
  let a (t : α) := f t - mean S p f
  have ha : mean S p a = 0 := h.mean_sub _
  calc
    _ = ∑ x ∈ Unity.EntropyGain.words n S, ∑ i, ∑ j,
        weight p x * (a (x i) * a (x j)) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [← mul_sum, ← sum_mul, a, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ Unity.EntropyGain.words n S,
        weight p x * (a (x i) * a (x j)) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp [coordinate_moment h a ha, variance, a]

theorem Law.concentration (h : Law S p) (f : α → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hn : 0 < n) (hN : 100 * variance S p f ≤ (n : ℝ) * δ ^ 2) :
    loss (Unity.EntropyGain.words n S) (weight p) (Typical n δ (mean S p f) f) ≤ 1/100 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < ((n : ℝ) * δ)^2 := by positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ ∑ x ∈ Unity.EntropyGain.words n S, weight p x *
        ((∑ i, f (x i)) - (n : ℝ) * mean S p f)^2 := by
      rw [loss, sum_mul]
      refine sum_le_sum fun x hx => ?_
      have hw := (h.words n).pos x hx
      by_cases ht : Typical n δ (mean S p f) f x
      · simp only [ite_eq_left ht, zero_mul]
        exact mul_nonneg hw.le (sq_nonneg _)
      · simp only [ite_eq_right ht]
        apply mul_le_mul_of_nonneg_left _ hw.le
        unfold Typical at ht
        exact (sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hn' hd)]; exact le_of_not_ge ht))
    _ = _ := h.centered_second_moment f n
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hN hn'.le]


/-- Pairing the coordinates commutes with forming the product law. -/
theorem loss_pairs (P : (Fin n → α) → (Fin n → α) → Prop) :
    loss (words n S ×ˢ words n S)
      (fun a => weight p a.1 * weight p a.2) (fun a => P a.1 a.2) =
    loss (words n (S ×ˢ S))
      (weight (fun a => p a.1 * p a.2)) (fun a => P (fun i => (a i).1) (fun i => (a i).2)) := by
  unfold loss
  refine sum_bij' (fun a _ i => (a.1 i, a.2 i))
      (fun b _ => ((fun i => (b i).1), (fun i => (b i).2))) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_words.mpr (fun i => mem_product.mpr
      ⟨mem_words.mp (mem_product.mp ha).1 i, mem_words.mp (mem_product.mp ha).2 i⟩)
  · intro b hb
    exact mem_product.mpr ⟨mem_words.mpr (fun i => (mem_product.mp (mem_words.mp hb i)).1),
      mem_words.mpr (fun i => (mem_product.mp (mem_words.mp hb i)).2)⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro a _
    simp only [weight, prod_mul_distrib]

def information (p : α → ℝ) (a : α) : ℝ := -Real.log (p a)

theorem Law.weight_log (h : Law S p) {x : Fin n → α}
    (hx : x ∈ Unity.EntropyGain.words n S) :
    Real.log (weight p x) = -(∑ i, information p (x i)) := by
  rw [weight, Real.log_prod (fun i _ => (h.pos (x i) (mem_words.mp hx i)).ne')]
  simp [information]

/-- A set of typical words has at most the expected exponential size. -/
theorem Law.typical_card (h : Law S p) (n : ℕ) (δ : ℝ) :
    (((Unity.EntropyGain.words n S).filter
      (Typical n δ (entropy S p) (information p))).card : ℝ) ≤
        Real.exp ((n : ℝ) * (entropy S p + δ)) := by
  let T := (Unity.EntropyGain.words n S).filter (Typical n δ (entropy S p) (information p))
  have ht : (∑ x ∈ T, weight p x) ≤ 1 := (h.words n).mass_le (filter_subset _ _)
  let u := (n : ℝ) * (entropy S p + δ)
  have lower (x) (hx : x ∈ T) : Real.exp (-u) ≤ weight p x := by
    obtain ⟨hw, hg⟩ := mem_filter.mp hx
    have hu := (abs_le.mp hg).2
    rw [← Real.le_log_iff_exp_le ((h.words n).pos x hw), h.weight_log hw]
    unfold u
    linarith
  have hli : (T.card : ℝ) * Real.exp (-u) ≤ 1 := by
    simpa using (sum_le_sum lower).trans ht
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-u))
  refine hli.trans_eq ?_
  change 1 = Real.exp u * Real.exp (-u)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end Unity.EntropyGain
