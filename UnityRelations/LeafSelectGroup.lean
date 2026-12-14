module

public import UnityRelations.LeafSelectShift

/-!
# One sample per tuple of root multisets

Samples with the same roots can use different coefficients. We keep one
witness per tuple only when applying the collision estimate, and count
all samples again when selecting the common tuple.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafSelect
open Unity.LeafBook Unity.MiddleScan Unity.LeafPotential Finset Real
open scoped Classical

theorem group_bound {α τ : Type} [Fintype τ] {n d H r : ℕ} {B C ρ : ℝ}
    (hr : 1 ≤ r) (hG : LeafGeometry.Bound C (2 ^ r)) (hC : 0 ≤ C)
    (hR : RowSpace.Bound B d ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, (2 ^ r) ^ 20 < p)
    (hdp : ∀ p ∈ d.primeFactors, p ≤ 2 ^ r)
    (hH : H ≤ 2 ^ r)
    (U : Batch α H) (g : τ → ℂ) (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (L : α → τ → Row) (w : τ → ℕ) (m : ℕ) (hι : Fintype.card τ ≤ m)
    (hL : ∀ x ∈ U.s, LeafHeavy.Valid d H m (L x))
    (hw : ∀ x ∈ U.s, ∀ i, (L x i).card = w i)
    (hz : ∀ x ∈ U.s, ∀ i, NoZero (L x i))
    (b : U.book.I → ℂ) (β : ℂ)
    (heq : ∀ x ∈ U.s, form U.book b x + (∑ i, g i * value (L x i)) = β)
    (T : Finset α) (ht : T ⊆ U.s) (hne : T.Nonempty)
    (j : ℕ) (he : ∀ x ∈ T, (2 : ℝ)^r * e U b (2^r) x ≤ ((j : ℝ) + 1) * m)
    (S : Finset (LeafHeavy.Entry τ)) (hs : ∀ x ∈ T, LeafHeavy.R (2^r) (L x) = S) :
    log ((T.image (LeafTuples.Rts L)).card : ℝ) ≤ m * log ρ + LeafTuples.K B C *
      (m + (delta U.book.a b (2^r) + 2 * ((j : ℝ) + 1) * m) / r + 1) := by
  let A := T.image (LeafTuples.Rts L)
  have hA : A.Nonempty := hne.image _
  let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have hl (a : ↥A) : ∃ x ∈ T, LeafTuples.Rts L x = a.val := mem_image.mp a.property
  choose f hf hf' using hl
  let M : ↥A → τ → Row := fun a => L (f a)
  have hfi : Function.Injective (LeafTuples.Rts M) := by
    intro a a' he'
    apply Subtype.ext
    rw [← hf' a, ← hf' a']
    exact he'
  have hfU (a) := ht (hf a)
  have hy : LeafTuples.target M g β = fun a => form U.book b (f a) := by
    funext a
    exact (eq_sub_of_add_eq (heq _ (hfU a))).symm
  let D := delta U.book.a b (2^r) + 2 * ((j : ℝ) + 1) * m
  have hD : 0 ≤ D := add_nonneg (delta_nonneg _ _ (Batch.power_ge hr)) (by positivity)
  have hc' : exp (-D) ≤ LeafEnergy.collision (LeafTuples.target M g β) (2^r) := by
    rw [hy]
    exact collision U b hr f hfU (fun a => he _ (hf a))
  have h := LeafTuples.card_bound hr hD hG hC hR hB hρ hn hd hc hnp hdp hH hι
    g hi hg M (fun a => hL _ (hfU a)) w (fun a => hw _ (hfU a)) (fun a => hz _ (hfU a))
    hfi S (fun a => hs _ (hf a)) β hc'
  rw [Fintype.card_coe] at h
  exact h

end Unity.LeafSelect
end
