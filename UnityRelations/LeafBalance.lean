module

public import UnityRelations.LeafBookStep
public import UnityRelations.LeafSelectDefs
public import UnityRelations.LeafSelectFibre

/-!
# Paying for a large increment

Fixing the fresh coefficient vector costs at most three times the
number of new occurrences times the binary scale. We pay for this
only when the increment of the old point cost is large. Otherwise
the joint equation alone suffices.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafBalance
open Unity.LeafBook Unity.LeafPotential Unity.LeafShift Finset Real
open scoped Classical

variable {α J : Type} [Fintype J] {H r : ℕ} {A k : ℝ}

theorem labels_cost (hr : 1 ≤ r) (hh : H ≤ 2^r)
    (s : Finset α) (hs : s.Nonempty) (c : α → J → ℤ)
    (hc : ∀ x ∈ s, ∀ i, (c x i).natAbs ≤ H) :
    log ((s.image c).card : ℝ) ≤ 3 * r * Fintype.card J := by
  have hp := Batch.power_ge hr
  have h₀ : (0:ℝ) < (s.image c).card := Nat.cast_pos.mpr (card_pos.mpr (hs.image c))
  have h₁ := LeafRegister.image_card c hc
  have h₂ : 2*H+1 ≤ ((2:ℕ)^r)^3 := by
    let p := (2:ℕ)^r
    have hs : 3 ≤ p^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hp 2)
    have hm := Nat.mul_le_mul_right p hs
    change 2*H+1 ≤ p^3
    change 2 ≤ p at hp
    change H ≤ p at hh
    rw [pow_succ]
    omega
  have h₃ := h₁.trans (Nat.pow_le_pow_left h₂ _)
  refine (Real.log_le_log h₀ (Nat.cast_le.mpr h₃)).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  have h := Batch.log_cutoff r
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

theorem absorb {j m r Δ p e : ℝ} (hk : 0 ≤ k) (hA : k + 3 ≤ A)
    (hr : 1 ≤ r) (hj : 1 ≤ j) (hm : 0 ≤ m) (hd : 0 ≤ Δ)
    (he : j*m ≤ p*e) :
    k * (j*m + Δ/r) + 3*r*m ≤ A * (Δ/r + p*r*e) := by
  have ha : 0 ≤ A := by linarith
  have hr' := zero_le_one.trans hr
  have hj' := zero_le_one.trans hj
  have h₁ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg hj' hm) hr) hk
  have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm hj)
    (by positivity : (0:ℝ) ≤ 3*r)
  have h₃ := mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ) ≤ r*(j*m))
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr') ha
  have h₅ := mul_le_mul_of_nonneg_right (show k ≤ A by linarith) (div_nonneg hd hr')
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem advance (hk : 0 ≤ k) (hA : k + 3 ≤ A) (hr : 1 ≤ r) (hh : H ≤ 2^r)
    (U : Batch α H) (b : U.book.I → ℂ) (Q : J → ℂ) (β : ℂ) (c : α → J → ℤ)
    (hc : ∀ w ∈ U.s, ∀ i, (c w i).natAbs ≤ H)
    (he : ∀ w ∈ U.s, form U.book b w + (∑ i, (c w i : ℂ) * Q i) = β)
    (j : ℕ) (hj : ∀ w ∈ U.s, (j:ℝ) * Fintype.card J ≤ (2:ℝ)^r * LeafSelect.e U b (2^r) w) :
    ∃ V : Batch α H, U.Next V ∧ V.book.size = U.book.size + Fintype.card J ∧
      (∀ i, Known V.s V.book (fun w => (c w i : ℂ))) ∧
      U.score A r + k * (j * (Fintype.card J : ℝ) + delta U.book.a b (2^r) / r) ≤
        V.score A r + 12*A*(Fintype.card J : ℝ) := by
  have ha : 0 ≤ A := by linarith
  have hd := delta_nonneg U.book.a b (Batch.power_ge hr)
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · obtain ⟨V, hv, _, hvn, hknown, hb⟩ := U.ordinary b ha hr Q β c hc he
    refine ⟨V, hv, hvn, hknown, ?_⟩
    rw [Nat.cast_zero, zero_mul, zero_add]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith : k ≤ A)
      (div_nonneg hd (Nat.cast_nonneg _))) _).trans hb
  obtain ⟨s, hs, hn, i, hi, hl⟩ := LeafSelect.common U.s U.ne c
  let T := U.cut s hs hn
  let z := hn.choose
  have hz : z ∈ s := hn.choose_spec
  have heq (w) (hw : w ∈ T.s) : form T.book b w = form U.book b z := by
    change w ∈ s at hw
    have h₁ := (he w (hs hw)).trans (he z (hs hz)).symm
    rw [hi w hw, hi z hz] at h₁
    exact add_right_cancel h₁
  obtain ⟨V, hv, _, hvn, hknown, hb⟩ := T.measured b ha hr (form U.book b z) c
    (fun w hw => hc w (hs hw)) heq (LeafSelect.e U b (2^r) z) le_rfl
  have hcost : U.score A r - T.score A r ≤ 3 * r * Fintype.card J := by
    refine (U.cut_score (A := A) (r := r) s hs hn).le.trans ?_
    linarith only [hl, labels_cost hr hh U.s U.ne c hc]
  have hnum := absorb hk hA (by exact_mod_cast hr : (1:ℝ) ≤ r)
    (by exact_mod_cast hj' : (1:ℝ) ≤ j) (Nat.cast_nonneg _) hd (hj z (hs hz))
  refine ⟨V, (U.next_cut s hs hn).trans hv, hvn, hknown, ?_⟩
  change T.score A r + A * (delta U.book.a b (2^r) / r +
    (2:ℝ)^r * r * LeafSelect.e U b (2^r) z) ≤ _ at hb
  linarith only [hcost, hb, hnum]

end Unity.LeafBalance
