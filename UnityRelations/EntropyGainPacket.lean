module

public import UnityRelations.EntropyGainSets

/-! Shannon's tensor-power argument with explicit finite sample errors.
No measure-theoretic limit of events is needed. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise Classical

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G} {p : G → ℝ}

/-- Apply the concentration bound on the pair alphabet, using the actual
pushforward law of the difference for the information function. -/
private theorem difference_concentration (h : Law S p) {δ : ℝ} (hd : 0 < δ)
    {n : ℕ} (hn : 0 < n)
    (hv : 100 * variance (S ×ˢ S) (fun a => p a.1 * p a.2)
      (fun a => information (difference S p) (a.1-a.2)) ≤ (n : ℝ) * δ^2) :
    loss (words n S ×ˢ words n S) (fun a => weight p a.1 * weight p a.2)
      (fun a => a.1 - a.2 ∈ (words n (S - S)).filter
        (Typical n δ (diffEntropy S p) (information (difference S p)))) ≤ 1/100 := by
  let f (a : G × G) := information (difference S p) (a.1 - a.2)
  have he : mean (S ×ˢ S) (fun a => p a.1 * p a.2) f = diffEntropy S p :=
    (mean_difference S p (information (difference S p))).symm
  have hc := (h.prod h).concentration f hd hn hv
  rw [he] at hc
  rw [loss_pairs (fun x y => x - y ∈ (words n (S - S)).filter
    (Typical n δ (diffEntropy S p) (information (difference S p))))]
  refine le_trans (le_of_eq ?_) hc
  unfold loss
  refine sum_congr rfl fun a ha => ?_
  have hw : ((fun i => (a i).1) - (fun i => (a i).2)) ∈ words n (S - S) :=
    mem_words.mpr fun i => sub_mem_sub (mem_product.mp (mem_words.mp ha i)).1
      (mem_product.mp (mem_words.mp ha i)).2
  simp only [mem_filter, hw, true_and, Typical, Pi.sub_apply, f]

/-- Every positive tolerance yields a finite set of low-cost words, with
the predicted exponential cardinality and small difference set. -/
theorem Law.packet (h : Law S p) (ℓ : G → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Finset (Fin n → G),
      (∀ x ∈ A, ∑ i, ℓ (x i) ≤ n * (mean S p ℓ + δ)) ∧
      Real.exp (n * (entropy S p - 2*δ)) ≤ (A.card : ℝ) ∧
      ((A - A).card : ℝ) ≤ Real.exp (n * (2*doubling S p + 6*δ)) * A.card := by
  let v := variance (S ×ˢ S) (fun a => p a.1 * p a.2)
      (fun a => information (Unity.EntropyGain.difference S p) (a.1-a.2))
  obtain ⟨n, hN⟩ := exists_nat_gt (max 0 (max (Real.log 2 / δ)
    (max (100 * variance S p (information p) / δ^2)
      (max (100 * variance S p ℓ / δ^2) (100 * v / δ^2)))))
  simp only [max_lt_iff, div_lt_iff₀ hd, div_lt_iff₀ (sq_pos_of_pos hd)] at hN
  obtain ⟨hn', hh, hi, hl, hv⟩ := hN
  have hn : 0 < n := by exact_mod_cast hn'
  let W := Unity.EntropyGain.words n S
  let P (x : Fin n → G) := Typical n δ (entropy S p) (information p) x ∧
    Typical n δ (mean S p ℓ) ℓ x
  let T := (Unity.EntropyGain.words n (S - S)).filter
    (Typical n δ (diffEntropy S p) (information (Unity.EntropyGain.difference S p)))
  have hP : loss W (weight p) P ≤ 2/100 := by
    refine ((h.words n).loss_and _ _).trans ?_
    have hi' := h.concentration (information p) hd hn hi.le
    have hl' := h.concentration ℓ hd hn hl.le
    exact (add_le_add hi' hl').trans (by norm_num)
  have hT : (T.card : ℝ) ≤ Real.exp (n * (diffEntropy S p + δ)) :=
    h.difference.typical_card n δ
  have atom (x) (hx : x ∈ W) (hg : P x) :
      weight p x ≤ Real.exp (-(n * (entropy S p - 2*δ))) / 2 := by
    have hi'' := (abs_le.mp hg.1).1
    rw [← Real.log_le_log_iff ((h.words n).pos x hx) (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, h.weight_log hx]
    linarith
  obtain ⟨A, ha, large, small⟩ := (h.words n).small_difference_set P T _ _ hP
    (difference_concentration h hd hn hv.le) atom hT
  refine ⟨n, hn, A, ?_, large, ?_⟩
  · intro x hx
    have hu := (abs_le.mp (ha x hx).2.2).2
    linarith
  · have he : 2 * ((n : ℝ) * (diffEntropy S p + δ) - n * (entropy S p - 2*δ)) =
        n * (2*doubling S p + 6*δ) := by unfold doubling; ring
    rwa [he] at small

/-- Finitary exponential form of the GGMT input. -/
theorem GGMT.extract (gg : GGMT G) {n : ℕ} (A : Finset (Fin n → G))
    {L κ : ℝ} (hl : Real.exp L ≤ (A.card : ℝ))
    (hk : ((A - A).card : ℝ) ≤ Real.exp κ * A.card) :
    ∃ B : Finset (Fin n → G), B ⊆ A ∧
      Real.exp (L - 17 * κ) ≤ (B.card : ℝ) ∧
      (dimension B : ℝ) ≤ (40 / Real.log 2) * κ := by
  have ha : (A : Set (Fin n → G)).Nonempty := by
    have hc := lt_of_lt_of_le (Real.exp_pos L) hl
    exact (Finset.card_pos.mp (by exact_mod_cast hc)).to_set
  have hd : (Nat.card ((A : Set (Fin n → G)) - (A : Set (Fin n → G))) : ℝ) ≤ Real.exp κ *
      Nat.card (A : Set (Fin n → G)) := by
    rw [← Finset.coe_sub]
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hk
  obtain ⟨B, hBA, hsize, hdim⟩ := gg n ha hd
  have hf : B.Finite := A.finite_toSet.subset hBA
  refine ⟨hf.toFinset, ?_, ?_, ?_⟩
  · exact fun x hx => hBA (hf.mem_toFinset.mp hx)
  · rw [← Nat.card_eq_card_finite_toFinset hf]
    refine le_trans ?_ hsize
    rw [Real.rpow_def_of_pos (Real.exp_pos κ), Real.log_exp]
    have he : L - 17 * κ = κ * (-17 : ℝ) + L := by ring
    rw [he, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by simpa using hl) (Real.exp_pos _).le
  · rw [dimension, hf.coe_toFinset]
    rwa [Real.log_exp] at hdim

end Unity.EntropyGain
