module

public import UnityRelations.BernoulliTail
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! One finite sample for all candidate coordinates. Inputs are the
actual coefficient positions (each used once), real/imaginary coordinates
of the far summands, and the Gram weights. -/
namespace Unity.RoughSample

open Finset BernoulliTail Real
open scoped BigOperators Classical
noncomputable section

variable {S X A : Type*} [Fintype S]
  (d : ℝ) (g : X → S → ℝ) (v : S → A → ℝ)

def variance (x : X) : ℝ := ∑ s, g x s ^ 2

def varianceRead (z : S → Bool) (x : X) : ℝ := (∑ s, g x s ^ 2 * bit (z s)) / d

def forget (x : X) (a : A) : ℝ := ∑ s, g x s * v s a

def read (z : S → Bool) (x : X) (a : A) : ℝ :=
  (∑ s, g x s * v s a * bit (z s)) / d

def Bad (τ ε : ℝ) (z : S → Bool) (x : X) : Prop :=
  (2 * τ < variance g x ∧ varianceRead d g z x ≤ τ) ∨
    (variance g x ≤ 2 * τ ∧ ∃ a, ε < |read d g v z x a - forget g v x a|)

private theorem variance_diff_pos (hd : 0 < d) (z : S → Bool) (x : X) :
    centered d (fun s => g x s ^ 2) z = d * (varianceRead d g z x - variance g x) := by
  unfold centered varianceRead variance
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  field_simp

private theorem value_diff (hd : 0 < d) (z : S → Bool) (x : X) (a : A) :
    centered d (fun s => g x s * v s a) z = d * (read d g v z x a - forget g v x a) := by
  unfold centered read forget
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  field_simp

private theorem mass_mono (hd : 0 ≤ d) (hD : d ≤ 1) {U V : Finset (S → Bool)} (h : U ⊆ V) :
    mass d U ≤ mass d V :=
  sum_le_sum_of_subset_of_nonneg h (fun z _ _ => weight_nonneg d hd hD z)

private theorem mass_union (hd : 0 ≤ d) (hD : d ≤ 1) (U V : Finset (S → Bool)) :
    mass d (U ∪ V) ≤ mass d U + mass d V := by
  have hh : mass d (U ∪ V) + mass d (U ∩ V) = mass d U + mass d V := sum_union_inter
  have hg : 0 ≤ mass d (U ∩ V) := sum_nonneg (fun z _ => weight_nonneg d hd hD z)
  linarith

private theorem mass_biUnion (hd : 0 ≤ d) (hD : d ≤ 1) {B : Type*} (U : Finset B)
    (V : B → Finset (S → Bool)) : mass d (U.biUnion V) ≤ ∑ j ∈ U, mass d (V j) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [mass]
  | @insert j U hj ih =>
    rw [biUnion_insert,sum_insert hj]
    exact (mass_union d hd hD _ _).trans (add_le_add_right ih _)

set_option maxHeartbeats 900000 in
theorem bad_mass [Fintype A] (hd : 0 < d) (hD : d ≤ 1) {M H τ ε Λ : ℝ}
    (hM : 0 < M) (hH : 0 < H) (hτ : 0 < τ) (hε : 0 < ε)
    (hg : ∀ x s, |g x s| ≤ M) (hv : ∀ s a, |v s a| ≤ H)
    (hΛ₁ : Λ ≤ d * τ / (8 * M^2))
    (hΛ₂ : Λ ≤ d * ε^2 / (8 * H^2 * τ))
    (hΛ₃ : Λ ≤ d * ε / (2 * M * H)) (x : X) :
    mass d (univ.filter (fun z => Bad d g v τ ε z x)) ≤
      (1 + 2 * Fintype.card A) * exp (-Λ) := by
  let W := variance g x
  have sq (s : S) : g x s ^ 2 ≤ M^2 := by
    nlinarith only [sq_abs (g x s), hg x s, abs_nonneg (g x s),hM]
  have hW : 0 ≤ W := sum_nonneg fun s _ => sq_nonneg _
  by_cases hWbig : 2 * τ < W
  · let t : ℝ := (4 * M^2)⁻¹
    have ht : 0 < t := by positivity
    have hstep (s : S) : |t * -(g x s ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos ht, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have he : t * M^2 = 1/4 := by dsimp [t]; field_simp
      linarith only [mul_le_mul_of_nonneg_left (sq s) ht.le,he]
    have hs : ∑ s, (-(g x s ^ 2))^2 ≤ M^2 * W := by
      change _ ≤ M^2 * ∑ s, g x s ^ 2
      rw [mul_sum]
      exact sum_le_sum fun s _ => by
        rw [neg_sq,pow_two]
        exact mul_le_mul_of_nonneg_right (sq s) (sq_nonneg _)
    have hmouth : (univ.filter (fun z => Bad d g v τ ε z x)) ⊆
        univ.filter (fun z => d * W / 2 ≤ centered d (fun s => -(g x s^2)) z) := by
      intro z hz
      have hbad := (mem_filter.mp hz).2
      have hbad' := ((hbad.resolve_right fun h => (not_le_of_gt hWbig) h.1)).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      have H := variance_diff_pos d g hd z x
      simp only [centered,neg_mul,sum_neg_distrib] at *
      change 2 * τ < variance g x at hWbig
      linarith only [H, mul_le_mul_of_nonneg_left hbad' hd.le,
        mul_le_mul_of_nonneg_left hWbig.le hd.le]
    refine (mass_mono d hd.le hD hmouth).trans
      ((upper_tail d hd.le hD (fun s => -(g x s^2)) ht.le hstep).trans ?_)
    have hh : t^2 * (d * ∑ s, (-(g x s^2))^2) - t * (d*W/2) ≤ -Λ := by
      have htM : t*M^2 = 1/4 := by dsimp [t]; field_simp
      have htD : t*d*τ/2 = d*τ/(8*M^2) := by dsimp [t]; field_simp; ring
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hd.le) (sq_nonneg t)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWbig.le hd.le) ht.le
      nlinarith only [h₁,h₂,hΛ₁,congrArg (fun y => t*d*W*y) htM,htD]
    exact (exp_le_exp.mpr hh).trans (le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right (by positivity)))
  · have hWs : W ≤ 2*τ := le_of_not_gt hWbig
    let t := min (ε/(4*H^2*τ)) (1/(M*H))
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have hte : t ≤ ε/(4*H^2*τ) := min_le_left _ _
    have htH : t ≤ 1/(M*H) := min_le_right _ _
    have htE : t * (4*H^2*τ) ≤ ε := (le_div_iff₀ (by positivity)).mp hte
    have htM : t * (M*H) ≤ 1 := (le_div_iff₀ (by positivity)).mp htH
    have htΛ : Λ ≤ t*d*ε/2 := by
      by_cases he : ε/(4*H^2*τ) ≤ 1/(M*H)
      · have he' : t = ε/(4*H^2*τ) := min_eq_left he
        rw [he',show (ε/(4*H^2*τ))*d*ε/2 = d*ε^2/(8*H^2*τ) by ring]
        exact hΛ₂
      · have he' : t = 1/(M*H) := min_eq_right (le_of_not_ge he)
        rw [he',show (1/(M*H))*d*ε/2 = d*ε/(2*M*H) by ring]
        exact hΛ₃
    let T (a : A) := univ.filter (fun z => d*ε ≤ |centered d (fun s => g x s * v s a) z|)
    have hsub : univ.filter (fun z => Bad d g v τ ε z x) ⊆ (univ : Finset A).biUnion T := by
      intro z hz
      obtain ⟨a,ha⟩ := ((mem_filter.mp hz).2.resolve_left (fun h => hWbig h.1)).2
      apply mem_biUnion.mpr
      refine ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [value_diff d g v hd,abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left ha.le hd.le
    have hA (a : A) : mass d (T a) ≤ 2 * exp (-Λ) := by
      have hincr (s : S) : |t * (g x s * v s a)| ≤ 1 := by
        rw [abs_mul,abs_mul,abs_of_pos ht]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hg x s) (hv s a)
          (abs_nonneg _) hM.le) ht.le).trans htM
      have hs : ∑ s, (g x s * v s a)^2 ≤ 2*τ*H^2 := by
        calc
          _ ≤ ∑ s, g x s ^ 2 * H^2 := by
            apply sum_le_sum
            intro s _
            rw [mul_pow]
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            nlinarith only [sq_abs (v s a),hv s a,abs_nonneg (v s a),hH]
          _ = W*H^2 := by simp [W,variance,sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hWs (sq_nonneg _)
      refine (abs_tail d hd.le hD _ ht.le hincr).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr ?_) (by norm_num))
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hd.le) (sq_nonneg t)
      have h₂ := mul_le_mul_of_nonneg_left htE (show 0 ≤ t*d/2 by positivity)
      nlinarith only [h₁,h₂,htΛ]
    refine (mass_mono d hd.le hD hsub).trans ((mass_biUnion d hd.le hD univ T).trans ?_)
    calc
      _ ≤ ∑ _ : A, 2 * exp (-Λ) := sum_le_sum (fun a _ => hA a)
      _ ≤ _ := by simp [sum_const,nsmul_eq_mul]; nlinarith only [(exp_pos (-Λ)).le]


variable (S)

theorem expected_bit (i : S) : ∑ z : S → Bool, weight d z * bit (z i) = d := by
  classical
  let f (j : S) (b : Bool) : ℝ := if j = i then bw d b * bit b else bw d b
  have h (z : S → Bool) : weight d z * bit (z i) = ∏ j, f j (z j) := by
    rw [weight, ← mul_prod_erase univ (fun j => bw d (z j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => f j (z j)) (mem_univ i)]
    have hf : (∏ j ∈ univ.erase i, f j (z j)) = ∏ j ∈ univ.erase i, bw d (z j) :=
      prod_congr rfl (fun j hj => by simp [f,(mem_erase.mp hj).1])
    rw [hf,show f i (z i) = bw d (z i)*bit (z i) by simp [f]]
    ring
  simp_rw [h]
  rw [← Fintype.prod_sum f,← mul_prod_erase univ _ (mem_univ i)]
  have hh (j : S) (hj : j ∈ univ.erase i) : (∑ b : Bool, f j b) = 1 := by
    simp [f,(mem_erase.mp hj).1,bw]
  rw [prod_eq_one hh]
  simp [f,bw,bit]

variable {S} [Fintype X]

def numberSelected (z : S → Bool) : ℝ := ((univ.filter (fun s => z s = true)).card : ℝ)

def numberBad (τ ε : ℝ) (z : S → Bool) : ℝ :=
  ((univ.filter (fun x => Bad d g v τ ε z x)).card : ℝ)

theorem expected_selected : ∑ z : S → Bool, weight d z * numberSelected z =
    d * Fintype.card S := by
  unfold numberSelected
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  change (∑ z : S → Bool, weight d z * ∑ s, (if z s = true then (1:ℝ) else 0)) = _
  change (∑ z : S → Bool, weight d z * ∑ s, bit (z s)) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [expected_bit S d]
  simp [mul_comm]

theorem expected_bad (τ ε β : ℝ)
    (hb : ∀ x, mass d (univ.filter (fun z => Bad d g v τ ε z x)) ≤ β) :
    ∑ z : S → Bool, weight d z * numberBad d g v τ ε z ≤ β * Fintype.card X := by
  unfold numberBad
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : X, β := by
      apply sum_le_sum
      intro x _
      have h := hb x
      unfold mass at h
      rw [sum_filter] at h
      simpa only [mul_ite,mul_one,mul_zero] using h
    _ = _ := by simp [mul_comm]

private theorem markov_four (hd : 0 ≤ d) (hD : d ≤ 1) (f : (S → Bool) → ℝ)
    (hf : ∀ z, 0 ≤ f z) (M : ℝ) (hM : 0 < M) (he : ∑ z, weight d z * f z ≤ M) :
    mass d (univ.filter (fun z => 4*M < f z)) ≤ 1/4 := by
  let U := univ.filter (fun z => 4*M < f z)
  have hb : mass d U * (4*M) ≤ M := calc
    _ = ∑ z ∈ U, weight d z * (4*M) := sum_mul U _ _
    _ ≤ ∑ z ∈ U, weight d z * f z := sum_le_sum
      (fun z hz => mul_le_mul_of_nonneg_left (mem_filter.mp hz).2.le (weight_nonneg d hd hD z))
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ =>
      mul_nonneg (weight_nonneg d hd hD z) (hf z))).trans he
  have hb := (le_div_iff₀ (show 0 < 4*M by positivity)).mpr hb
  exact hb.trans_eq (by field_simp)

theorem exists_good_sample [Nonempty S] [Nonempty X]
    (hd : 0 < d) (hD : d ≤ 1) (τ ε β : ℝ) (hβ : 0 < β)
    (hb : ∀ x, mass d (univ.filter (fun z => Bad d g v τ ε z x)) ≤ β) :
    ∃ z : S → Bool, numberSelected z ≤ 4*d*Fintype.card S ∧
      numberBad d g v τ ε z ≤ 4*β*Fintype.card X := by
  have hS : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  let U := univ.filter (fun z : S → Bool => 4*(d*Fintype.card S) < numberSelected z)
  let V := univ.filter (fun z : S → Bool => 4*(β*Fintype.card X) < numberBad d g v τ ε z)
  have hU : mass d U ≤ 1/4 := markov_four d hd.le hD numberSelected
    (fun _ => by unfold numberSelected; positivity) _ (by positivity) (expected_selected d).le
  have hV : mass d V ≤ 1/4 := markov_four d hd.le hD (numberBad d g v τ ε)
    (fun _ => by unfold numberBad; positivity) _ (by positivity) (expected_bad d g v τ ε β hb)
  have h : U ∪ V ≠ univ := by
    intro he
    have h := (mass_union d hd.le hD U V).trans (add_le_add hU hV)
    rw [he, show mass d (univ : Finset (S → Bool)) = 1 from weight_sum d] at h
    norm_num at h
  have hz : ∃ z, z ∉ U ∪ V := by
    by_contra! he
    exact h (eq_univ_of_forall he)
  obtain ⟨z,hz⟩ := hz
  simp only [mem_union,U,V,mem_filter,mem_univ,true_and,not_or,not_lt] at hz
  exact ⟨z,by simpa only [mul_assoc] using hz⟩

end
end Unity.RoughSample
