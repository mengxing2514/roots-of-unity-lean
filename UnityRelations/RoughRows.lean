module

public import UnityRelations.RoughRowsTuple
public import UnityRelations.RoughRowsRecover
public import UnityRelations.RoughRowsSpace
public import UnityRelations.RoughConnectedProduct

@[expose] public section

/-!
# Counting free rational representations with fixed exceptional roots

The exceptional roots and the multiplicities of the other projections
are fixed across the family. Each multiset gives a different tuple of
rows. Their common affine constraint has dimension at most the number
of exceptional occurrences.
-/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Unity.RowSpace Finset Module
open scoped Classical

variable {n d k : ℕ} {B : Finset ℂ} {C ρ : ℝ}

theorem count (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hB : LinearIndepOn ℚ id (B : Set ℂ))
    (h : Bound C d ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (E : Multiset ℂ) (u : B → ℕ) (F : Finset (Multiset ℂ))
    (hf : ∀ M ∈ F, Valid n d M ∧ outside n d B M = E ∧ multiplicity n d B M = u) :
    (F.card : ℝ) ≤ C^(E.card + 1 + 2 * ∑ b, u b) * ρ^(∑ b, u b) := by
  obtain ⟨l,hl⟩ := dual B hB
  let G := F.image (rows n d B)
  have he : G.card = F.card := by
    refine card_image_of_injOn ?_
    intro M hM N hN hrows
    obtain ⟨hm,ho,_⟩ := hf M hM
    obtain ⟨hn',ho',_⟩ := hf N hN
    exact hm.eq_of_rows hn' hc (ho.trans ho'.symm) hrows
  have hg : ∀ S ∈ G, (∀ i, (S i).card = u i) ∧
      RowsAt d (space n d l E) (fun i => l i 1) S := by
    intro S hS
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hS
    obtain ⟨hm,ho,hu⟩ := hf M hM
    exact ⟨fun i => (rows_card n d B M i).trans (congrFun hu i),hm.affine hn hd hc hl ho⟩
  let _ : Module.Finite ℚ (space n d l E) := by unfold space; infer_instance
  have hb := h.multi_affine hC hρ (space n d l E) (fun i => l i 1) u G hg
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC
    (Nat.add_le_add_right (Nat.add_le_add_right (space_rank n d l E) _) _)) (pow_nonneg hρ _))

theorem count_length (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hB : LinearIndepOn ℚ id (B : Set ℂ))
    (h : Bound C d ρ) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (E : Multiset ℂ) (u : B → ℕ) (F : Finset (Multiset ℂ))
    (hf : ∀ M ∈ F, Valid n d M ∧ outside n d B M = E ∧ multiplicity n d B M = u)
    (hl : ∀ M ∈ F, M.card = k) :
    (F.card : ℝ) ≤ C^(E.card + 1 + 2 * (k-E.card)) * ρ^(k-E.card) := by
  rcases F.eq_empty_or_nonempty with he | ⟨M,hM⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (pow_nonneg hρ _)
  have hm := length_eq n d B M
  obtain ⟨_,ho,hu⟩ := hf M hM
  rw [ho,hu,hl M hM] at hm
  have hb := count hn hd hc hB h hC hρ E u F hf
  rwa [show (∑ b, u b) = k - E.card by omega] at hb

theorem count_uniform (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hB : LinearIndepOn ℚ id (B : Set ℂ))
    (h : Bound C d ρ) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (E : Multiset ℂ) (u : B → ℕ) (F : Finset (Multiset ℂ))
    (hf : ∀ M ∈ F, Valid n d M ∧ outside n d B M = E ∧ multiplicity n d B M = u)
    (hl : ∀ M ∈ F, M.card = k) :
    (F.card : ℝ) ≤ C^(2*k+1) * ρ^k := by
  have hc₀ := zero_le_one.trans hC
  have hρ₀ := zero_le_one.trans hρ
  rcases F.eq_empty_or_nonempty with he | ⟨M,hM⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg hc₀ _) (pow_nonneg hρ₀ _)
  have hm := length_eq n d B M
  obtain ⟨_,ho,hu⟩ := hf M hM
  rw [ho,hu,hl M hM] at hm
  exact (count hn hd hc hB h hC hρ₀ E u F hf).trans
    (mul_le_mul (pow_le_pow_right₀ hC (by omega)) (pow_le_pow_right₀ hρ (by omega))
      (pow_nonneg hρ₀ _) (pow_nonneg hc₀ _))

end Unity.RoughRows
end
