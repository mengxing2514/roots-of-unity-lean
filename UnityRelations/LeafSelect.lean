module

public import UnityRelations.LeafSelectGroup
public import UnityRelations.LeafSelectCost
import Mathlib.Tactic.Linarith

/-! Selecting a nonempty subfamily with a common tuple of root multisets. -/

@[expose] public section
noncomputable section
namespace Unity.LeafSelect
open Unity.LeafBook Unity.MiddleScan Unity.LeafPotential Finset Real
open scoped Classical

theorem select {α τ : Type} [Fintype τ] {n d H r : ℕ} {B C ρ : ℝ}
    (hr : 1 ≤ r) (hG : LeafGeometry.Bound C (2 ^ r)) (hC : 0 ≤ C)
    (hR : RowSpace.Bound B d ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, (2 ^ r) ^ 20 < p)
    (hdp : ∀ p ∈ d.primeFactors, p ≤ 2 ^ r)
    (hdlog : log (d : ℝ) ≤ log 4 * ((2 ^ r : ℕ) : ℝ)) (_hH₁ : 1 ≤ H) (hH : H ≤ 2 ^ r)
    (U : Batch α H) (g : τ → ℂ) (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (L : α → τ → Row) (w : τ → ℕ) (m : ℕ) (hm : 0 < m) (hι : Fintype.card τ ≤ m)
    (hL : ∀ x ∈ U.s, LeafHeavy.Valid d H m (L x))
    (hw : ∀ x ∈ U.s, ∀ i, (L x i).card = w i)
    (hz : ∀ x ∈ U.s, ∀ i, NoZero (L x i))
    (b : U.book.I → ℂ) (β : ℂ)
    (heq : ∀ x ∈ U.s, form U.book b x + (∑ i, g i * value (L x i)) = β) :
    ∃ s ⊆ U.s, s.Nonempty ∧ ∃ j : ℕ, ∃ M : τ → Multiset ℂ,
      (∀ x ∈ s, (∀ i, (L x i).map Prod.fst = M i) ∧
        (j : ℝ) * m ≤ (2 : ℝ)^r * e U b (2^r) x) ∧
      log (U.s.card : ℝ) ≤ log (s.card : ℝ) + m * log ρ +
        K' B C * (((j : ℝ) + 1) * m + delta U.book.a b (2^r) / r) := by
  have hp := Batch.power_ge hr
  obtain ⟨T, ht, hne, j, hj, hc₁⟩ := choose_bucket U b hp hm
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hj
  obtain ⟨V, hv, hvn, R, hvR, hc₂⟩ :=
    choose_record hd hdlog hH hι L T hne (fun x hx => hL _ (ht hx))
  have hc₃ := group_bound hr hG hC hR hB hρ hn hd hc hnp hdp hH U g hi hg
    L w m hι hL hw hz b β heq V (hv.trans ht) hvn j (fun x hx => (hj _ (hv hx)).2) R hvR
  obtain ⟨s, hs, hsn, M, hsM, hc₄⟩ := common V hvn (LeafTuples.Rts L)
  refine ⟨s, hs.trans (hv.trans ht), hsn, j, M, ?_, ?_⟩
  · intro x hx
    exact ⟨congrFun (hsM _ hx), (hj _ (hv (hs hx))).1⟩
  · have hcost := allowance (j := j) hB hC hr hm (delta_nonneg U.book.a b hp)
    linarith only [hc₁, hc₂, hc₃, hc₄, hcost]

end Unity.LeafSelect
end
