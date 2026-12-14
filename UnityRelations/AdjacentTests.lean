module

public import UnityRelations.CyclotomicProduct

@[expose] public section

/-! Tensor products of adjacent differences, supported on two digits
per axis. They span the dual of the shortened cyclotomic ring:
the coefficient extractors telescope in each coordinate. -/

namespace Unity.AdjacentTests

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

def axis {m : ℕ} (j : Fin m) (t : Fin (m+1)) : ℤ :=
  (if t = j.succ then 1 else 0) - (if t = j.castSucc then 1 else 0)

def w (j : BasisDigits n) (t : Digits n) : ℤ :=
  ∏ p, axis (j p) (t p)

def box (j : BasisDigits n) : Finset (Digits n) :=
  univ.filter (fun t => ∀ p, t p = (j p).succ ∨ t p = (j p).castSucc)

def test (j : BasisDigits n) (c : Digits n → ℤ) : ℤ :=
  ∑ t, w n j t * c t

omit [DecidableEq P] in
theorem small (j : BasisDigits n) (t : Digits n) : |w n j t| ≤ 1 := by
  unfold w
  rw [Finset.abs_prod]
  apply prod_le_one₀
  · exact fun _ _ => abs_nonneg _
  · intro p _
    unfold axis
    split <;> split <;> norm_num

theorem vanishes (j : BasisDigits n) {t : Digits n} (ht : t ∉ box n j) :
    w n j t = 0 := by
  have h : ¬∀ p, t p = (j p).succ ∨ t p = (j p).castSucc := by simpa [box] using ht
  push Not at h
  obtain ⟨p,hp,hq⟩ := h
  exact prod_eq_zero (mem_univ p) (by simp [axis,hp,hq])

theorem card_box (j : BasisDigits n) : (box n j).card ≤ 2 ^ Fintype.card P := by
  let f (b : P → Bool) : Digits n := fun p =>
    if b p then (j p).succ else (j p).castSucc
  have hs : box n j ⊆ univ.image f := by
    intro t ht
    have ht' : ∀ p, t p = (j p).succ ∨ t p = (j p).castSucc := by simpa [box] using ht
    refine mem_image.mpr ⟨fun p => decide (t p = (j p).succ), mem_univ _, funext fun p => ?_⟩
    rcases ht' p with hp | hp
    · simp [f,hp]
    · have ha : (j p).castSucc ≠ (j p).succ := by intro he; have := congrArg Fin.val he; simp at this
      simp [f,hp,ha]
  apply (card_le_card hs).trans
  exact card_image_le.trans_eq (by simp)

private theorem axis_sum_zero {m : ℕ} (j : Fin m) :
    ∑ t : Fin (m+1), axis j t = 0 := by
  simp [axis,sum_sub_distrib]

private theorem axis_expand {m : ℕ} (j : Fin m) (t : Fin (m+1)) :
    axis j t = ∑ b : Fin m, digitCoeff t b * axis j b.succ := by
  refine Fin.cases ?_ (fun a => ?_) t
  · have h := axis_sum_zero j
    rw [Fin.sum_univ_succ] at h
    simp only [digitCoeff, ite_true, neg_one_mul, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h
  · simp [digitCoeff,Fin.succ_ne_zero,Fin.succ_inj,ite_mul]

theorem w_expand (j : BasisDigits n) (t : Digits n) :
    w n j t = ∑ b, w n j (short n b) * coeff n t b := by
  unfold w coeff short
  have he : (fun p => axis (j p) (t p)) =
      (fun p => ∑ b : Fin (n p), digitCoeff (t p) b * axis (j p) b.succ) :=
    funext fun p => axis_expand (j p) (t p)
  rw [he, Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => mul_comm _ _

theorem test_expand (j : BasisDigits n) (c : Digits n → ℤ) :
    test n j c = ∑ b, w n j (short n b) * canonical n c b := by
  unfold test canonical
  have he : (∑ t, w n j t * c t) =
      ∑ t, (∑ b, w n j (short n b) * coeff n t b) * c t :=
    sum_congr rfl fun t _ => congrArg (· * c t) (w_expand n j t)
  rw [he]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem axis_telescope {m : ℕ} (b : Fin m) (t : Fin (m+1)) :
    digitCoeff t b = ∑ j ∈ Iic b, axis j t := by
  let f (k : ℕ) : ℤ := if t.val = k then 1 else 0
  have h : (∑ j ∈ Iic b, axis j t) = ∑ k ∈ range (b.val+1), (f (k+1) - f k) := by
    refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have h : j ≤ b := mem_Iic.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le h)
    · intro i _ j _ he
      exact Fin.ext he
    · intro k hk
      have hh : k ≤ b.val := Nat.le_of_lt_succ (mem_range.mp hk)
      exact ⟨⟨k,hh.trans_lt b.isLt⟩,mem_Iic.mpr hh,rfl⟩
    · intro j _
      simp [axis,f,Fin.ext_iff]
  rw [h, sum_range_sub]
  by_cases hz : t = 0
  · subst t
    simp [digitCoeff,f]
  · have h0 : t.val ≠ 0 := fun e => hz (Fin.ext e)
    simp [digitCoeff,f,hz,h0,Fin.ext_iff]

set_option maxHeartbeats 1200000 in
theorem coeff_telescope (b : BasisDigits n) (t : Digits n) :
    coeff n t b = ∑ j with (∀ p, j p ≤ b p), w n j t := by
  let g (p : P) (j : Fin (n p)) := if j ≤ b p then axis j (t p) else 0
  calc
    coeff n t b = ∏ p, ∑ j, g p j := by
      unfold coeff
      apply prod_congr rfl
      intro p _
      rw [axis_telescope]
      change ∑ j ∈ Iic (b p), axis j (t p) = ∑ j, ite (j ≤ b p) (axis j (t p)) 0
      rw [← sum_filter]
      congr 1
      ext j
      simp
    _ = ∑ j : BasisDigits n, ∏ p, g p (j p) := (Fintype.prod_sum (fun p (j : Fin (n p)) => g p j) : _)
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : ∀ p, j p ≤ b p
      · simp [g,h,w]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨p,hp⟩ := h
        exact prod_eq_zero (mem_univ p) (by simp [g,hp])

theorem separates (c : Digits n → ℤ) (h : ∀ j, test n j c = 0) :
    canonical n c = 0 := by
  funext b
  unfold canonical
  simp_rw [coeff_telescope, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simpa [test,mul_comm] using h j

theorem height (j : BasisDigits n) (c : Digits n → ℤ) {H : ℕ} (h : ∀ t, |c t| ≤ H) :
    |test n j c| ≤ ((2 ^ Fintype.card P * H : ℕ) : ℤ) := by
  have he : test n j c = ∑ t ∈ box n j, w n j t * c t := by
    symm
    exact sum_subset (subset_univ _) (fun t _ ht => by rw [vanishes n j ht,zero_mul])
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (box n j).card • (H : ℤ) := by
      apply sum_le_card_nsmul
      intro t _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (small n j t)).trans (h t)
    _ ≤ _ := by
      rw [nsmul_eq_mul,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_box n j) (by positivity)

end
end Unity.AdjacentTests
