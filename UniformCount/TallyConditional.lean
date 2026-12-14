import UniformCount.TallyCosts
import UniformCount.FiniteEntropyBridge

/-! Conditional coding bounds for masks under two different contexts. -/

noncomputable section
namespace UniformCount.Tally

variable {Ω ι κ β γ : Type} [Fintype ι] [Fintype κ]

theorem cond_mask_le (j : ℕ) (s : Finset Ω) (x : Ω → ι → Bool) (z : Ω → β)
    {d : ℝ} (hd : (Fintype.card ι : ℝ) ≤ d) :
    UniformCount.cond s x z ≤
      (4 + η * j) * mean s (fun w => ones (x w)) + 2 * d * maskProb j :=
  (cond_le_ent s x z).trans (ent_mask_le j s x hd)

theorem cond_mask_step {j : ℕ} (s : Finset Ω)
    (x : Ω → ι → Bool) (y : Ω → κ → Bool) (z : Ω → β) (w : Ω → γ)
    {Q d h k e : ℝ}
    (hx : (Fintype.card ι : ℝ) ≤ d) (hy : (Fintype.card κ : ℝ) ≤ d)
    (hm₁ : mean s (fun v => ones (x v)) ≤ 7600 * e)
    (hm₂ : mean s (fun v => ones (y v)) ≤ 3300 * k + Q / (2 : ℝ)^j * d)
    (hcode : d * h ≤ 180 * k + mean s (fun v => ones (x v)) +
      UniformCount.cond s x z + UniformCount.cond s y w) :
    d * h ≤ 180 * k + 7600 * e +
      (4 + η * j) * (7600 * e + 3300 * k + Q / (2 : ℝ)^j * d) + 4 * maskProb j * d := by
  exact ent_mask_step s x y hx hy hm₁ hm₂
    (hcode.trans (add_le_add (add_le_add le_rfl (cond_le_ent s x z)) (cond_le_ent s y w)))

/-- Connect the numerical layer bounds to the conditional entropies of two
finite masks. The reconstruction inequality `hcode` is the input from the
decoder, with the N common zero blocks already subtracted. -/
theorem cond_mask_step_of_costs {j : ℕ}
    (s : Finset Ω) (x : Ω → ι → Bool) (y : Ω → κ → Bool) (z : Ω → β) (z' : Ω → γ)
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
    (hcode : d * h ≤ a + mean s (fun w => ones (x w)) + UniformCount.cond s x z +
      UniformCount.cond s y z') :
    d * h ≤ 180 * K + 7600 * (K + K') +
      (4 + η * j) * (7600 * (K + K') + 3300 * K + Q / (2 : ℝ)^j * d) +
      4 * maskProb j * d := by
  obtain ⟨_, _, hu, _, hv⟩ :=
    layer_costs hf hf' hdiff hr hr' hcut hcross hi hadj hfirst hV hsecond
  refine cond_mask_step s x y z z' hx hy hu ?_ ?_
  · exact hv.trans (add_le_add le_rfl hloss)
  · linarith only [hcode, hf.quotient]

end UniformCount.Tally
