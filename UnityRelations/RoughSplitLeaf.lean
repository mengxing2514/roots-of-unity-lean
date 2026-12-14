module

public import UnityRelations.RoughSplitProjection
public import UnityRelations.RoughRankBasic

/-!
# Uniqueness at the leaves of the prime splitting tree

For one prime each lower row is empty or contains only the root 1.
A connected set of size at least two has positive rank defect, so no
digit can be missing.
-/

@[expose] public section
noncomputable section
namespace Unity.RoughSplit
open Finset Unity.RoughConnected
open scoped Classical

variable {p : ℕ} {S : Finset ℂ}

theorem Valid.empty (h : Valid ∅ S) : S = {1} := by
  have hr : ∀ z ∈ S, z ^ 1 = 1 := by simpa [modulus] using h.root
  exact (RoughRank.at_one hr).resolve_left h.nonempty.ne_empty

theorem Valid.leaf_root (h : Valid {p} S) : ∀ z ∈ S, z ^ p = 1 := by
  simpa [modulus] using h.root

theorem Valid.leaf_prime (h : Valid {p} S) : p.Prime :=
  h.prime p (mem_singleton_self _)

private theorem leaf_defect (h : Valid {p} S) : RoughRank.rank S + 1 ≤ S.card := by
  have hc : p.Coprime 1 := Nat.coprime_one_right _
  have hn := h.card_two (singleton_nonempty p)
  have hmap : S.image (proj p 1) = S := by
    calc
      _ = S.image id := Finset.image_congr fun z hz => proj_self hc (h.leaf_root z hz)
      _ = _ := Finset.image_id
  have hmap' : S.image (proj 1 p) = {1} := by
    calc
      _ = S.image (fun _ => (1 : ℂ)) := Finset.image_congr fun z hz =>
        proj_kill hc.symm (h.leaf_root z hz)
      _ = _ := image_const h.nonempty _
  have hk := rankbudget h.leaf_prime.pos (Nat.zero_lt_one) hc
    (S := S) (by simpa only [Nat.mul_one] using h.leaf_root) h.connected hn
  rw [hmap,hmap'] at hk
  change RoughRank.rank S + RoughRank.rank {1} ≤ S.card at hk
  rwa [RoughRank.rank_singleton one_ne_zero] at hk

theorem Valid.leaf_le (h : Valid {p} S) : p ≤ S.card := by
  obtain ⟨T,ht,hcard,hr⟩ := RoughRank.split (n := 1) (S := S) Nat.zero_lt_one
    h.leaf_prime h.leaf_prime.not_dvd_one (by simpa only [Nat.one_mul] using h.leaf_root)
  have hrank (i : Fin p) : RoughRank.rank (T i) = (T i).card := by
    rcases RoughRank.at_one (ht i) with h | h
    · rw [h,RoughRank.rank_empty,card_empty]
    · rw [h,RoughRank.rank_singleton one_ne_zero,card_singleton]
  have h₀ := leaf_defect h
  have hl (j : Fin p) : 1 ≤ (T j).card := by
    have hj := hr j
    simp only [hrank,hcard] at hj
    omega
  calc
    p = ∑ _ : Fin p, 1 := by simp
    _ ≤ ∑ j, (T j).card := sum_le_sum fun j _ => hl j
    _ = _ := hcard

theorem Valid.leaf_eq (h : Valid {p} S) : S = Polynomial.nthRootsFinset p (1 : ℂ) := by
  refine Finset.eq_of_subset_of_card_le (fun z hz =>
    (Polynomial.mem_nthRootsFinset h.leaf_prime.pos (1 : ℂ)).mpr (h.leaf_root z hz)) ?_
  rw [(Complex.isPrimitiveRoot_exp p h.leaf_prime.ne_zero).card_nthRootsFinset]
  exact h.leaf_le

theorem Valid.leaf_card (h : Valid {p} S) : S.card = p := by
  rw [h.leaf_eq,(Complex.isPrimitiveRoot_exp p h.leaf_prime.ne_zero).card_nthRootsFinset]

theorem Valid.leaf (h : Valid {p} S) (z : ℂ) : z ∈ S ↔ z ^ p = 1 := by
  rw [h.leaf_eq]
  exact Polynomial.mem_nthRootsFinset h.leaf_prime.pos 1

theorem Valid.leaf_unique {T : Finset ℂ} (h : Valid {p} S) (ht : Valid {p} T) : S = T :=
  h.leaf_eq.trans ht.leaf_eq.symm

end Unity.RoughSplit
end
