module

public import UnityRelations.SampledRankDefs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
## Choosing a basis at small total degree

Use an increasing sequence of sampling squares. The cost of the next
square is charged only to rows still missing from the span. This lets
a square-summable estimate on missing dimensions control a sum of degrees.
-/

@[expose] public section
noncomputable section

namespace Unity.SampledBasis

open Module Submodule
open scoped Classical

abbrev Grid := ℕ × ℕ

def size (a : Grid) : ℕ := a.1 + a.2

def box (T : ℕ) : Finset Grid := Finset.range (10*T) ×ˢ Finset.range (10*T)

theorem mem_box {a : Grid} {T : ℕ} :
    a ∈ box T ↔ a.1 < 10*T ∧ a.2 < 10*T := by
  simp [box]

theorem box_mono {S T : ℕ} (h : S ≤ T) : box S ⊆ box T := by
  intro a ha
  rw [mem_box] at ha ⊢
  omega

variable {J : Type*} [Fintype J]

def dim (v : Grid → J → ℂ) (T : ℕ) : ℕ :=
  finrank ℂ (span ℂ (v '' (box T : Set Grid)))

def total (v : Grid → J → ℂ) (K : ℕ) : ℕ :=
  ∑ T ∈ Finset.range K, (Fintype.card J - dim v T)

omit [Fintype J] in
private theorem span_card (v : Grid → J → ℂ) (s : Finset Grid)
    (hs : LinearIndepOn ℂ v (s : Set Grid)) :
    finrank ℂ (span ℂ (v '' (s : Set Grid))) = s.card := by
  have hi : LinearIndependent ℂ (fun a : s => v a) := hs
  have he : Set.range (fun a : s => v a) = v '' (s : Set Grid) := by
    ext x
    simp
  rw [← he, finrank_span_eq_card hi, Fintype.card_coe]

theorem dim_le (v : Grid → J → ℂ) (T : ℕ) : dim v T ≤ Fintype.card J := by
  unfold dim
  simpa using (span ℂ (v '' (box T : Set Grid))).finrank_le

theorem grow (v : Grid → J → ℂ) (T : ℕ) :
    ∃ s : Finset Grid, s ⊆ box T ∧ LinearIndepOn ℂ v (s : Set Grid) ∧
      s.card = dim v T ∧
      (∑ p ∈ s, size p) + 20*T*(Fintype.card J - s.card) ≤ 20 * total v T := by
  classical
  induction T with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_⟩
    · simpa only [Finset.coe_empty] using linearIndepOn_empty ℂ v
    · rw [dim, show box 0 = ∅ by simp [box], Finset.coe_empty, Set.image_empty, span_empty]
      simp
    · simp
  | succ T ih =>
    obtain ⟨s, hsub, hind, hcard, hcost⟩ := ih
    have hinc : (s : Set Grid) ⊆ (box (T+1) : Set Grid) :=
      hsub.trans (box_mono (Nat.le_succ _))
    let U := hind.extend hinc
    have huf : U.Finite := (box (T+1)).finite_toSet.subset (hind.extend_subset hinc)
    let u := huf.toFinset
    have hu : (u : Set Grid) = U := huf.coe_toFinset
    have hsu : s ⊆ u := fun p hp => huf.mem_toFinset.mpr (hind.subset_extend hinc hp)
    have hux : u ⊆ box (T+1) := fun p hp => hind.extend_subset hinc (huf.mem_toFinset.mp hp)
    have hui : LinearIndepOn ℂ v (u : Set Grid) := hu.symm ▸ hind.linearIndepOn_extend hinc
    have huc : u.card = dim v (T+1) := by
      rw [← span_card v u hui, hu, dim]
      exact congrArg (fun S : Submodule ℂ (J → ℂ) => finrank ℂ S)
        (hind.span_image_extend_eq_span_image hinc)
    refine ⟨u, hux, hui, huc, ?_⟩
    have hnew : (∑ p ∈ u \ s, size p) ≤ (u.card-s.card) * (20 * (T+1)) := by
      have hh := Finset.sum_le_card_nsmul (u \ s) size (20*(T+1)) (by
        intro p hp
        have := mem_box.mp (hux (Finset.mem_sdiff.mp hp).1)
        unfold size
        omega)
      simpa only [Finset.card_sdiff_of_subset hsu, smul_eq_mul] using hh
    have hlt : u.card ≤ Fintype.card J := huc.le.trans (dim_le v _)
    have hadd : u.card - s.card + (Fintype.card J - u.card) = Fintype.card J - s.card := by
      have := Finset.card_le_card hsu
      omega
    have ht : total v (T+1) = total v T + (Fintype.card J - s.card) := by
      rw [total, Finset.sum_range_succ, total, hcard]
    rw [← Finset.sum_sdiff hsu, ht]
    calc
      _ ≤ (u.card-s.card) * (20*(T+1)) + (∑ p ∈ s, size p) +
          20*(T+1)*(Fintype.card J-u.card) := Nat.add_le_add_right (Nat.add_le_add_right hnew _) _
      _ = (∑ p ∈ s, size p) + 20*(T+1)*(Fintype.card J-s.card) := by
        rw [← hadd]; ring
      _ = ((∑ p ∈ s, size p) + 20*T*(Fintype.card J-s.card)) +
          20*(Fintype.card J-s.card) := by ring
      _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right hcost _

theorem basis_of_total (v : Grid → J → ℂ) {K : ℕ} (hK : total v K < K) :
    ∃ s : Finset Grid, s.card = Fintype.card J ∧
      LinearIndepOn ℂ v (s : Set Grid) ∧ (∑ p ∈ s, size p) ≤ 20 * total v K := by
  obtain ⟨s, _, hi, hc, hb⟩ := grow v K
  refine ⟨s, ?_, hi, by omega⟩
  have he := hc.le.trans (dim_le v K)
  by_contra h
  have hmul := Nat.mul_le_mul_left (20*K) (show 1 ≤ Fintype.card J - s.card by omega)
  omega

end Unity.SampledBasis
