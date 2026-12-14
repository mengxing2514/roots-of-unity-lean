module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# A weighted basis of a projection

Removing the first layer of positive weights reduces their maximum by
one. A basis chosen in the remaining layers extends to a basis on the
first layer, preserving the weight already recovered there. The basic
rank inequality pays for each layer separately.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughGreedy
open Unity.RoughConnected Finset Submodule
open scoped Classical

variable {δ : ℝ} {S T : Finset ℂ}

private theorem extend (ht : T ⊆ S) (hi : LinearIndepOn ℚ id (T : Set ℂ)) :
    ∃ B : Finset ℂ, B ⊆ S ∧ T ⊆ B ∧ LinearIndepOn ℚ id (B : Set ℂ) ∧
      (∀ x ∈ S, x ∈ span ℚ (B : Set ℂ)) ∧ rank S = B.card := by
  obtain ⟨b, hbs, htb, hs, hb⟩ := exists_linearIndepOn_id_extension hi
    (show (T : Set ℂ) ⊆ (S : Set ℂ) from ht)
  let B := (S.finite_toSet.subset hbs).toFinset
  have he : (B : Set ℂ) = b := Set.Finite.coe_toFinset _
  rw [← he] at hbs htb hs hb
  have heq : span ℚ (S : Set ℂ) = span ℚ (B : Set ℂ) :=
    le_antisymm (span_le.mpr hs) (span_mono hbs)
  refine ⟨B, hbs, htb, hb, fun _ hx => hs hx, ?_⟩
  rw [rank, heq, finrank_span_finset_eq_card hb]

private theorem first_layer (w : ℂ → ℕ) (h : ∀ x ∈ S, 0 < w x) :
    (∑ x ∈ S, (w x : ℝ)) = S.card + ∑ x ∈ S, ((w x - 1 : ℕ) : ℝ) := by
  have he (x) (hx : x ∈ S) : (w x : ℝ) = 1 + ((w x - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show w x = 1 + (w x - 1) by have := h x hx; omega)
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  simp

private theorem layers (N : ℕ) (S : Finset ℂ) (w : ℂ → ℕ)
    (hw : ∀ x ∈ S, w x ≤ N)
    (h : ∀ T : Finset ℂ, T ⊆ S → (1 - δ) * (T.card : ℝ) ≤ (rank T : ℝ)) :
    ∃ B : Finset ℂ, B ⊆ S ∧ LinearIndepOn ℚ id (B : Set ℂ) ∧
      (1 - δ) * (∑ x ∈ S, (w x : ℝ)) ≤ ∑ x ∈ B, (w x : ℝ) := by
  induction N generalizing S w with
  | zero =>
    have hz : ∑ x ∈ S, (w x : ℝ) = 0 := Finset.sum_eq_zero fun x hx => by
      rw [Nat.eq_zero_of_le_zero (hw x hx), Nat.cast_zero]
    refine ⟨∅, empty_subset _, ?_, by simp [hz]⟩
    rw [Finset.coe_empty]
    exact linearIndependent_empty ℚ ℂ
  | succ N ih =>
    let T := S.filter fun x => 0 < w x
    have ht : T ⊆ S := filter_subset _ _
    have hp : ∀ x ∈ T, 0 < w x := fun _ hx => (mem_filter.mp hx).2
    have hw' : ∀ x ∈ T, w x - 1 ≤ N := fun x hx => by have := hw x (ht hx); omega
    obtain ⟨C, hct, hci, hcw⟩ := ih T (fun x => w x - 1) hw'
      (fun D hd => h D (hd.trans ht))
    obtain ⟨B, hb, hcb, hbi, _, heq⟩ := extend hct hci
    refine ⟨B, hb.trans ht, hbi, ?_⟩
    have hs : (∑ x ∈ T, (w x : ℝ)) = ∑ x ∈ S, (w x : ℝ) := by
      apply Finset.sum_subset ht
      intro x hx hn
      have : ¬0 < w x := fun hpos => hn (mem_filter.mpr ⟨hx, hpos⟩)
      rw [Nat.eq_zero_of_not_pos this, Nat.cast_zero]
    have hl : (∑ x ∈ C, ((w x - 1 : ℕ) : ℝ)) ≤ ∑ x ∈ B, ((w x - 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcb (fun _ _ _ => Nat.cast_nonneg _)
    have hm := h T ht
    rw [heq] at hm
    rw [← hs, first_layer w hp, first_layer w (S := B) (fun x hx => hp x (hb hx)), mul_add]
    exact add_le_add hm (hcw.trans hl)

/-- For nonnegative integer weights, recover at least a fraction
`1 - δ` of the total on a basis. -/
theorem weighted (S : Finset ℂ) (w : ℂ → ℕ)
    (h : ∀ T : Finset ℂ, T ⊆ S → (1 - δ) * (T.card : ℝ) ≤ (rank T : ℝ)) :
    ∃ B : Finset ℂ, B ⊆ S ∧ LinearIndepOn ℚ id (B : Set ℂ) ∧
      (∀ x ∈ S, x ∈ span ℚ (B : Set ℂ)) ∧
      (1 - δ) * (∑ x ∈ S, (w x : ℝ)) ≤ ∑ x ∈ B, (w x : ℝ) := by
  obtain ⟨T, ht, hi, hw⟩ := layers (S.sup w) S w (fun _ hx => le_sup hx) h
  obtain ⟨B, hb, htb, hbi, hs, _⟩ := extend ht hi
  exact ⟨B, hb, hbi, hs, hw.trans (Finset.sum_le_sum_of_subset_of_nonneg htb
    (fun _ _ _ => Nat.cast_nonneg _))⟩

/-- Use the cardinality of each fibre as its weight. This counts the
omitted positions with all their multiplicities. -/
theorem choose {ι : Type*} (f : ι → ℂ) (s : Finset ι)
    (h : ∀ T : Finset ℂ, T ⊆ s.image f → (1 - δ) * (T.card : ℝ) ≤ (rank T : ℝ)) :
    ∃ B : Finset ℂ, B ⊆ s.image f ∧ LinearIndepOn ℚ id (B : Set ℂ) ∧
      (∀ x ∈ s.image f, x ∈ span ℚ (B : Set ℂ)) ∧
      ((s.filter fun i => f i ∉ B).card : ℝ) ≤ δ * s.card := by
  obtain ⟨B, hb, hi, hs, hw⟩ :=
    weighted (s.image f) (fun x => (s.filter fun i => f i = x).card) h
  refine ⟨B, hb, hi, hs, ?_⟩
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image,
    Finset.sum_card_fiberwise_eq_card_filter] at hw
  have he := congrArg (fun n : ℕ => (n : ℝ))
    (s.card_filter_add_card_filter_not (fun i => f i ∈ B))
  rw [Nat.cast_add] at he
  linarith only [he, hw]

end Unity.RoughGreedy
end
