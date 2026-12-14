module

public import UnityRelations.MomentInductionDefs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Numerical bounds for a single induction step. -/
namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.RectangleEntropy
noncomputable section

variable {B : List ℕ} {A D θ e x z : ℝ} {p q d l : ℕ}

theorem eta_nonneg (A : ℝ) (B : List ℕ) : 0 ≤ eta A B := by
  induction B with
  | nil => simp [eta]
  | cons b B ih =>
    change 0 ≤ Real.exp (-A * b / 20) + eta A B
    exact add_nonneg (Real.exp_pos _).le ih

theorem eta_cons (A : ℝ) (q : ℕ) (B : List ℕ) :
    eta A (q :: B) = eta A B + Real.exp (-A*q/20) := by
  simp [eta,add_comm]

theorem target_cons (A : ℝ) (q p : ℕ) (B : List ℕ) :
    target A (q :: B) p = (q : ℝ)^3 * budget A B (eta A (q :: B)) p := by
  simp only [target,budget,List.prod_cons,Nat.cast_mul,mul_pow,mul_assoc]

theorem budget_lower (hm : 0 < B.prod) (he : 0 ≤ e) :
    Real.exp (-A * (p : ℝ)) ≤ budget A B e p := by
  have h₁ : (1 : ℝ) ≤ B.prod := by exact_mod_cast (show 1 ≤ B.prod from hm)
  have h₂ := one_le_pow₀ h₁ (n := 3)
  have h₃ : -A * (p : ℝ) ≤ -(A-e) * (p : ℝ) := by
    linarith only [mul_nonneg he (Nat.cast_nonneg p : (0 : ℝ) ≤ _)]
  exact (Real.exp_le_exp.mpr h₃).trans (le_mul_of_one_le_left (Real.exp_pos _).le h₂)

theorem budget_fast (hm : 0 < B.prod) (he : e ≤ 1) (hD : 1 ≤ D)
    (hA : 1000 * (D+1) ≤ A) (hsize : Real.log (B.prod : ℝ) ≤ D * (p : ℝ)) :
    budget A B e p ≤ fast A p := by
  have hm' : (0 : ℝ) < B.prod := by exact_mod_cast hm
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  unfold budget fast
  rw [← Real.exp_log (pow_pos hm' 3),Real.log_pow,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  norm_num at hsize ⊢
  linarith only [hsize,mul_le_mul_of_nonneg_right hA hp,
    mul_le_mul_of_nonneg_right hD hp,mul_le_mul_of_nonneg_right he hp,hp]

theorem fast_le_one (hA : 0 ≤ A) (p : ℕ) : fast A p ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith only [mul_nonneg hA (Nat.cast_nonneg p : (0 : ℝ) ≤ _)]

theorem inserted_le_one (hA : 0 ≤ A) (q : ℕ) : inserted A q ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith only [mul_nonneg hA (Nat.cast_nonneg q : (0 : ℝ) ≤ _)]

theorem fast_small (hA : 1000 ≤ A) (hqp : q ≤ p) :
    2 * (q : ℝ) * fast A p ≤ 1 := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hq : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hb : 2 * (q : ℝ) ≤ Real.exp (99/100*A*p) := by
    linarith only [Real.add_one_le_exp (99/100*A*p),
      mul_le_mul_of_nonneg_right hA hp,hp,hq]
  unfold fast
  rw [neg_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact hb

private theorem root_exp (x : ℝ) (hp : 1 ≤ p) :
    Real.exp (x*p) ^ (1 / (p : ℝ)) = Real.exp x := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [← Real.exp_mul,mul_assoc,mul_one_div,div_self hp',mul_one]

private theorem root_pow_bound {a x : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (h : a ^ (1 / (p : ℝ)) ≤ Real.exp x) : a ≤ Real.exp (x*p) := by
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg ha _) h p
  rw [one_div,Real.rpow_inv_natCast_pow ha (by omega),← Real.exp_nat_mul,mul_comm] at ht
  exact ht

theorem one_add_rpow_le_two (hx : 0 ≤ x) (hx' : x ≤ 1) {u : ℝ} (hu : u ≤ 1) :
    (1+x)^u ≤ (2 : ℝ) := by
  have hl : (1 : ℝ) ≤ 1+x := by linarith
  calc
    _ ≤ (1+x)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl hu
    _ ≤ _ := by rw [Real.rpow_one]; linarith

/-- The two nonzero events in the translated sum and Hölder's
inequality give the required pointwise decay. -/
theorem point_bound (hA : 1000 ≤ A) (hd : 1 ≤ d) (hx : 0 ≤ x) (hx' : x ≤ fast A d) :
    2 * x ^ (1/(d : ℝ)) * (1+x) ^ (((d : ℝ)-1)/d) ≤ Real.exp (-(9/10)*A) := by
  have hd' : 0 < (d : ℝ) := by positivity
  have h₁ := Real.rpow_le_rpow hx hx' (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  rw [fast,root_exp _ hd] at h₁
  have h₂ := one_add_rpow_le_two hx (hx'.trans (fast_le_one (by linarith) d))
    (show ((d : ℝ)-1)/d ≤ 1 from (div_le_iff₀ hd').mpr (by linarith))
  have h₄ : 4 ≤ Real.exp (9/100*A) := by linarith only [hA,Real.add_one_le_exp (9/100*A)]
  calc
    _ ≤ 2 * Real.exp (-(99/100)*A) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
        (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = 4 * Real.exp (-(99/100)*A) := by ring
    _ ≤ Real.exp (9/100*A) * Real.exp (-(99/100)*A) :=
      mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The entropy gain is uniform as soon as θq ≥ 128. -/
theorem grid_decay {W Z : ℝ} (hA : 1000 ≤ A) (hq : 1 ≤ q) (hp : q ≤ p)
    (hθ : 0 < θ) (hlarge : 128 ≤ θ * (q : ℝ))
    (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hx : 0 ≤ x) (hx' : x ≤ inserted A q)
    (hnorm : W ^ (1/(p : ℝ)) ≤ Z ^ (1/(q : ℝ)))
    (hu : 0 < Z → ∃ s : ℝ, 9/10*A/4 ≤ s ∧
      Real.log Z ≤ 2 * (q : ℝ) * Real.log (1+x) - θ/5 * (q : ℝ)^2 * s) :
    W ≤ Real.exp (-(2*A)*p) := by
  have ha : 0 ≤ A := by linarith
  have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hb : Z ≤ Real.exp (-(2*A)*q) := by
    rcases hZ.eq_or_lt with e | hz
    · rw [← e]; exact (Real.exp_pos _).le
    obtain ⟨s,hs,hl⟩ := hu hz
    have hlog : Real.log (1+x) ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+x),
        hx'.trans (inserted_le_one ha q)]
    apply (Real.log_le_iff_le_exp hz).mp
    linarith only [hl,mul_le_mul_of_nonneg_left hlog hq',
      mul_le_mul_of_nonneg_left hs (show 0 ≤ θ * (q : ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right hlarge (mul_nonneg ha hq'),
      mul_le_mul_of_nonneg_right hA hq',hq']
  apply root_pow_bound hW (hq.trans hp)
  have he := hnorm.trans (Real.rpow_le_rpow hZ hb (by positivity))
  rwa [root_exp _ hq] at he

/-- Binomial choices of the exceptional positions. The supplied smallness
has a factor two of slack, so a geometric majorant of exp suffices. -/
theorem sum_choices (h0 : 0 ≤ z) (hz : 2 * (q : ℝ) * z ≤ 1) :
    (∑ l ∈ Finset.Icc 1 (q/4), (q.choose l : ℝ)*z^l) ≤ 2 * (q : ℝ) * z := by
  let f (l : ℕ) := (q.choose l : ℝ)*z^l
  have hsum : (∑ l ∈ Finset.range (q+1), f l) = (z+1)^q := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun l _ => by simp [f,mul_comm]
  have hsub : insert 0 (Finset.Icc 1 (q/4)) ⊆ Finset.range (q+1) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_range] at hi ⊢
    omega
  have hf : (∑ l ∈ insert 0 (Finset.Icc 1 (q/4)), f l) ≤ (z+1)^q :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))).trans_eq hsum
  rw [Finset.sum_insert (by simp),show f 0 = 1 by simp [f]] at hf
  have he : (z+1)^q ≤ 1 + 2 * (q : ℝ) * z := by
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ z+1) (Real.add_one_le_exp z) q
    rw [← Real.exp_nat_mul] at hu
    have ht : 0 ≤ (q : ℝ) * z := by positivity
    have hlt : (q : ℝ)*z < 1 := by linarith only [hz]
    refine (hu.trans (Real.exp_bound_div_one_sub_of_interval ht hlt)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1-(q : ℝ)*z)).mpr
    linarith only [mul_nonneg ht (sub_nonneg.mpr hz)]
  exact (add_le_add_iff_left 1).mp (hf.trans he)

end
end Unity.MomentInduction
