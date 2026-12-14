module

public import UnityRelations.HeightLowerCombine

@[expose] public section

/-! Fixed length amplification, with a bound uniform in the conductor
and in the size of the block. -/
noncomputable section
namespace Unity.HeightLower

open Unity.CyclotomicSlice Unity.RootColour Unity.Growth Unity.Variable Unity.HeightEdges
open Finset
open scoped Classical

variable {m H H' d N : ℕ} {S : Finset ℂ}

/-- The third prime supplies two distinct sixth roots of sum one. -/
theorem pair_block (hH : 1 ≤ H) : ∃ T, Block 2 H 2 T := by
  obtain ⟨v,hv,hs,hi⟩ := prime_row (n := 2) (p := 3) (by decide) ⟨1,rfl⟩
    (by decide) (by decide)
  let T := univ.image v
  have hc : T.card = 2 := by
    rw [show T = univ.image v from rfl, card_image_of_injective _ hi.injective, card_univ,
      Fintype.card_fin]
  have hroot (z) (hz : z ∈ T) : z ^ (3 * 2) = 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hv i
  have hsum : ∑ z ∈ T, z = 1 := by
    rw [show T = univ.image v from rfl, sum_image hi.injective.injOn]
    exact hs
  refine ⟨T, hc, hroot, (fun _ => 1), fun z _ => ⟨one_ne_zero,hH⟩, ?_, ?_⟩
  · simpa using hsum
  · intro A hA hn
    simp only [Int.cast_one, one_mul]
    by_cases h : A.card = 1
    · obtain ⟨z, rfl⟩ := card_eq_one.mp h
      rw [sum_singleton]
      exact (show IsRoot z from ⟨_, by decide, hroot z (hA (mem_singleton_self _))⟩).ne_zero
    · have hpos := hn.card_pos
      rw [eq_of_subset_of_card_le hA (by omega), hsum]
      exact one_ne_zero

theorem block_mono (h : Block m H d S) (hH : H ≤ H') : Block m H' d S := by
  obtain ⟨hc, hr, b, hb, hs, hf⟩ := h
  exact ⟨hc, hr, b, fun z hz => ⟨(hb z hz).1, (hb z hz).2.trans hH⟩, hs, hf⟩

theorem block_pool (hm : 0 < m) (h : Block m H d S) : Pool (B (6*m)) H S := by
  refine ⟨fun z hz => ⟨_, by positivity, h.2.1 z hz⟩, ?_, h.2.2⟩
  intro z hz
  apply mem_B (show 0 < 6*m by positivity) (x := ⟨z, ?_⟩)
  rw [show 6*m = (3*m)*2 by ring, pow_mul, h.2.1 z hz, one_pow]

theorem unit_pool (K : Subfield ℂ) (hH : 1 ≤ H) : Pool K H {1} := by
  refine ⟨?_, ?_, fun _ => 1, fun _ _ => ⟨one_ne_zero, hH⟩, by simp, ?_⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨1, by decide, one_pow _⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact K.one_mem
  · intro A hA hn
    have he : A = {1} := eq_of_subset_of_card_le hA (by rw [card_singleton]; exact hn.card_pos)
    simp [he]

theorem two_pool (hm : 0 < m) (hH : 1 ≤ H) :
    ∃ T, Pool (B (6*m)) H T ∧ T.card = 2 := by
  obtain ⟨T,hT⟩ := pair_block hH
  refine ⟨T, ⟨fun z hz => ⟨_, by decide, hT.2.1 z hz⟩, ?_, hT.2.2⟩, hT.1⟩
  intro z hz
  have hz6 : z ^ 6 = 1 := hT.2.1 z hz
  exact mem_B (by positivity : 0 < 6*m) ⟨z, by rw [pow_mul, hz6, one_pow]⟩

/-- Use an independently selected block in each of l directions. The
remaining directions get two terms or one term. -/
theorem amplify (hm : 0 < m) (hH : 1 ≤ H) (hd : 2 ≤ d) (hdu : d ≤ 2*m)
    (hN : 300 * m ^ 3 ≤ N) (F : Finset (Finset ℂ)) (hF : ∀ S ∈ F, Block m H d S) :
    ∃ l : ℕ, d*l ≤ N ∧ N ≤ d*l + 32*m^2 ∧
    ∃ A : Finset (Fin (N+1) → ℂ), (∀ z ∈ A, z ∈ Distinct H (N+1)) ∧
      A.card = N.factorial * F.card ^ l := by
  have hm3 : m ≤ m^3 := by
    simpa using Nat.pow_le_pow_right hm (by decide : (1 : ℕ) ≤ 3)
  have hdiv : 4*(6*m)*(6*m)+2 ≤ N/d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    refine (Nat.mul_le_mul_left _ hdu).trans ?_
    nlinarith
  obtain ⟨b,hl,hu,v,hv,hs,hi⟩ := directions (n := 6*m) (by omega) ⟨3*m, by omega⟩
    (N/d + d) (by omega)
  obtain ⟨l,r,hlr,he,herr⟩ := split_length (C := 2*(6*m)) hd
    (by omega : 2 * (d + 2*(6*m)) ≤ N) hl hu
  have hlen : d*l ≤ N := by
    have ht : (d-1)*l + l = d*l := by
      rw [← Nat.succ_mul, show (d-1).succ = d by omega]
    omega
  have hex : d * (d + 2*(6*m) + 2) ≤ 32*m^2 := by
    have h := Nat.mul_le_mul hdu (show d + 2*(6*m) + 2 ≤ 16*m by omega)
    nlinarith
  refine ⟨l, hlen, herr.trans (Nat.add_le_add_left hex _), ?_⟩
  obtain ⟨T,hT,ht⟩ := two_pool hm hH
  let I := Fin l ⊕ Fin r ⊕ Fin (b-(l+r))
  have hI : Fintype.card I = b := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e : I ≃ Fin b := Fintype.equivOfCardEq (by rw [hI, Fintype.card_fin])
  let P : I → Finset (Finset ℂ) :=
    Sum.elim (fun _ => F) (Sum.elim (fun _ => {T}) (fun _ => {{1}}))
  let len : I → ℕ := Sum.elim (fun _ => d) (Sum.elim (fun _ => 2) (fun _ => 1))
  have hg : ∀ i, ∀ S ∈ P i, Pool (B (6*m)) H S ∧ S.card = len i := by
    rintro (i | (i | i)) S h
    · exact ⟨block_pool hm (hF S h), (hF S h).1⟩
    · obtain rfl : S = T := mem_singleton.mp h
      exact ⟨hT, ht⟩
    · obtain rfl : S = ({1} : Finset ℂ) := mem_singleton.mp h
      exact ⟨unit_pool _ hH, card_singleton _⟩
  have hprod : ∏ i, (P i).card = F.card ^ l := by
    simp [I, P, Fintype.prod_sum_type]
  have hsize : ∑ i, len i = N := by
    simp only [I, len, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hmul : l*d = (d-1)*l + l := by
      rw [mul_comm l, ← Nat.succ_mul, show (d-1).succ = d by omega]
    omega
  rw [← hprod]
  exact pack hH (hi.comp e e.injective) (fun i => hv (e i)) ((e.sum_comp v).trans hs) P len hg hsize

end Unity.HeightLower
end
