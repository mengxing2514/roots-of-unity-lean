import UniformCount.TallyEntropy

/-!
# Numerical propagation of the local costs

`Fees` records the two inequalities in (A). They are preserved under summing
over nodes and averaging over a finite sample. The remaining inequalities
only use scalar information about ranks, intersections, cuts and errors.
-/

noncomputable section
namespace UniformCount.Tally

open Real

/-- The quotient charge a and the conditional entropy deficit b. -/
structure Fees (K a b : ℝ) : Prop where
  nonneg : 0 ≤ K
  quotient : a ≤ 180 * K
  deficit : b ≤ 360 * K

lemma logb_four_thirds : (2 : ℝ) / 5 ≤ logb 2 (4 / 3) := by
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) (by norm_num : (2 : ℝ)^2 ≤ (4 / 3 : ℝ)^5)
  have ht : logb 2 2 = 1 := div_self (log_pos (by norm_num)).ne'
  rw [logb_pow, logb_pow, ht] at hl
  norm_num at hl
  linarith only [hl]

/-- The support bound in logarithmic form. -/
lemma support_loss {L s H : ℝ}
    (hs : 0 ≤ s)
    (hp : H ≤ logb 2 ((2 : ℝ) ^ (2 * L) * (3 / 4 : ℝ) ^ s)) :
    (2 / 5) * s ≤ 2 * L - H := by
  have hi : logb 2 (3 / 4) = -logb 2 (4 / 3) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num]
    unfold logb
    rw [log_inv, neg_div]
  have hpw : logb 2 ((3 / 4 : ℝ) ^ s) = s * logb 2 (3 / 4) := by
    unfold logb
    rw [log_rpow (by norm_num), mul_div_assoc]
  rw [logb_mul (by positivity) (by positivity), logb_rpow (by norm_num) (by norm_num), hpw, hi] at hp
  linarith only [hp, mul_le_mul_of_nonneg_right logb_four_thirds hs]

/-- Deduce (A) at a single node. L denotes the original linear dimension,
and r the number of blocks of the final partition. -/
theorem node_fees {K I q u s t L r H Hpair a b : ℝ}
    (hI : 0 ≤ I) (hq : 0 ≤ q) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hqu : q + u ≤ 11 * (K - I))
    (hgap : 2 * L - Hpair ≤ 2 * (q + u) + I)
    (hsupport : Hpair ≤ logb 2 ((2 : ℝ) ^ (2 * L) * (3 / 4 : ℝ) ^ s))
    (ht : t ≤ 3 * s) (ha : a ≤ q + t)
    (hr : r ≤ L ∨ (r ≤ L + 1 ∧ 1 ≤ q + t))
    (hx : H = L + q - u) (hb : b = r - H + a) :
    Fees K a b := by
  have hK : 0 ≤ K := by linarith only [hI, hq, hu, hqu]
  have hs' : s ≤ 55 * K := by
    linarith only [support_loss hs hsupport, hgap, hqu, hI]
  have ha' : a ≤ 180 * K := by
    linarith only [hK, ha, ht, hs', hqu, hu, hI]
  refine ⟨hK, ha', ?_⟩
  rcases hr with hr | ⟨hr, hr'⟩
  · linarith only [hK, hr, hx, hb, ha', hu, hq, hI, hqu]
  · linarith only [hK, hr, hr', hx, hb, ha', ht, hs', hq, hI, hqu]

variable {Ω ι κ : Type}

lemma Fees.sum {K a b : Ω → ℝ} {s : Finset Ω} (hf : ∀ w ∈ s, Fees (K w) (a w) (b w)) :
    Fees (∑ w ∈ s, K w) (∑ w ∈ s, a w) (∑ w ∈ s, b w) := by
  constructor
  · exact Finset.sum_nonneg fun w hw => (hf w hw).nonneg
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw => (hf w hw).quotient
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw => (hf w hw).deficit

lemma Fees.average {K a b : Ω → ℝ} {s : Finset Ω} (hf : ∀ w ∈ s, Fees (K w) (a w) (b w)) :
    Fees (mean s K) (mean s a) (mean s b) := by
  have hf' := Fees.sum hf
  unfold mean
  constructor
  · exact div_nonneg hf'.nonneg (Nat.cast_nonneg _)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hf'.quotient (Nat.cast_nonneg _)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hf'.deficit (Nat.cast_nonneg _)

/-- Averaging the collision term in (9)–(11), with `cap` the available
entropy lower bound and `m ≤ Q * cap`. -/
lemma collision_bound (j : ℕ) {Q cap k N m d : ℝ}
    (hc : 0 < cap) (hk : 0 ≤ k) (hN : 0 ≤ N)
    (hd : d = N * k) (hdm : d ≤ m) (hQ : m ≤ Q * cap) :
    k^2 / cap * (N * (N - 1) / (2 : ℝ)^j) ≤ Q / (2 : ℝ)^j * d := by
  have hr : k * (N - 1) ≤ Q * cap := by linarith only [hd, hdm, hQ, hk]
  have hm := mul_le_mul_of_nonneg_right hr (mul_nonneg hN hk)
  subst d
  field_simp
  linarith only [hm]

/-- Recover (B) for the first mask and (D) for the prediction errors.
`T,T'` are the two successive conditional entropies, `r,r'` the expected
ranks, `i` the expected intersection dimension and `c` the expected cut count. -/
theorem layer_costs {K K' a b a' b' T T' r r' i c cross adj first V second loss : ℝ}
    (hf : Fees K a b) (hf' : Fees K' a' b')
    (hdiff : T - T' ≤ K)
    (hr : r = T - a + b) (hr' : r' = T' - a' + b')
    (hcut : T' ≤ 2 * a + r - c) (hcross : cross ≤ 2 * c)
    (hi : T' - a - a' ≤ i) (hadj : adj ≤ 3 * ((r-i) + (r'-i)))
    (hfirst : first ≤ 4 * adj + cross)
    (hV : V ≤ 3 * b + c) (hsecond : second ≤ 2 * V + loss) :
    c ≤ 541 * K ∧ (r-i) + (r'-i) ≤ 541 * (K + K') ∧
    first ≤ 7600 * (K + K') ∧ V ≤ 1621 * K ∧ second ≤ 3300 * K + loss := by
  have hc : c ≤ 541 * K := by
    linarith only [hr, hdiff, hcut, hf.quotient, hf.deficit]
  have hcod : (r-i) + (r'-i) ≤ 541 * (K + K') := by
    linarith only [hr, hr', hdiff, hi, hf.quotient, hf.deficit, hf'.quotient, hf'.deficit,
      hf'.nonneg]
  have hv : V ≤ 1621 * K := by linarith only [hV, hc, hf.deficit]
  refine ⟨hc, hcod, ?_, hv, ?_⟩
  · linarith only [hfirst, hadj, hcross, hc, hcod, hf.nonneg, hf'.nonneg]
  · linarith only [hsecond, hv, hf.nonneg]

/-- Connect the numerical layer bounds to the actual entropies of two
finite masks. The reconstruction inequality `hcode` is the input from the
decoder, with the N common zero blocks already subtracted. -/
theorem ent_mask_step_of_costs [Fintype ι] [Fintype κ] {j : ℕ}
    (s : Finset Ω) (x : Ω → ι → Bool) (y : Ω → κ → Bool)
    {Q d h K K' a b a' b' T T' r r' i c cross adj V loss : ℝ}
    (hx : (Fintype.card ι : ℝ) ≤ d) (hy : (Fintype.card κ : ℝ) ≤ d)
    (hf : Fees K a b) (hf' : Fees K' a' b')
    (hdiff : T - T' ≤ K)
    (hr : r = T - a + b) (hr' : r' = T' - a' + b')
    (hcut : T' ≤ 2 * a + r - c) (hcross : cross ≤ 2 * c)
    (hi : T' - a - a' ≤ i) (hadj : adj ≤ 3 * ((r-i) + (r'-i)))
    (hfirst : mean s (fun w => ones (x w)) ≤ 4 * adj + cross)
    (hV : V ≤ 3 * b + c)
    (hsecond : mean s (fun w => ones (y w)) ≤ 2 * V + loss)
    (hloss : loss ≤ Q / (2 : ℝ)^j * d)
    (hcode : d * h ≤ a + mean s (fun w => ones (x w)) + ent s x + ent s y) :
    d * h ≤ 180 * K + 7600 * (K + K') +
      (4 + η * j) * (7600 * (K + K') + 3300 * K + Q / (2 : ℝ)^j * d) +
      4 * maskProb j * d := by
  obtain ⟨_, _, hu, _, hv⟩ :=
    layer_costs hf hf' hdiff hr hr' hcut hcross hi hadj hfirst hV hsecond
  refine ent_mask_step s x y hx hy hu ?_ ?_
  · exact hv.trans (add_le_add le_rfl hloss)
  · linarith only [hcode, hf.quotient]

end UniformCount.Tally
