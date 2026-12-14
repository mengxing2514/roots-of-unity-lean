module

public import UnityRelations.RoughGluePattern
public import UnityRelations.RoughGlueProject
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the possible parents of two projected sets

The first and fourth components of a record are subsets of the full
grid. The middle two are the omitted vertices of each child. A
single degree budget works for all parent sizes up to t.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughGlue
open Unity.RoughConnected Finset
open scoped Classical

variable {n d N t : ℕ} {δ : ℝ} {X Z : Finset ℂ} {F : Finset (Finset ℂ)}

def decode (X Z : Finset ℂ) (p : Record) : Finset ℂ :=
  recover (rectangle (X \ p.2.1) (Z \ p.2.2.1)) p.1 p.2.2.2

theorem mem_decoded {S : Finset ℂ}
    (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d) (hδ : 0 ≤ δ)
    (hx' : ∀ T : Finset ℂ, T ⊆ X → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hz' : ∀ T : Finset ℂ, T ⊆ Z → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hr : ∀ z ∈ S, z ^ (n*d) = 1) (hs : Connected S) (hs2 : 2 ≤ S.card)
    (hst : S.card ≤ t) (hx : S.image (proj n d) = X) (hz : S.image (proj d n) = Z) :
    S ∈ (records X Z ⌊2 * δ * t⌋₊).image (decode X Z) := by
  obtain ⟨B, C, hb, hc', hi, hxB, hzC, hq⟩ :=
    choose_rectangle hn hd hc hδ hx' hz' hr hst hx hz
  obtain ⟨H, hH, hqH, hrec⟩ := exists_recover hi rfl hs hs2
  refine mem_image.mpr ⟨(S \ rectangle B C, X \ B, Z \ C, H), ?_, ?_⟩
  · simp only [records, mem_product, mem_small]
    exact ⟨⟨sdiff_subset.trans (parent_subset hc hr hx hz), hq⟩,
      ⟨sdiff_subset, hxB⟩, ⟨sdiff_subset, hzC⟩,
      hH.trans (rectangle_mono hb hc'), hqH.trans hq⟩
  · simpa only [decode, Finset.sdiff_sdiff_eq_self hb, Finset.sdiff_sdiff_eq_self hc'] using hrec

theorem card_le_nat (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d) (hδ : 0 ≤ δ)
    (_ht : t ≤ N) (hx : X.card ≤ N) (hz : Z.card ≤ N)
    (hx' : ∀ T : Finset ℂ, T ⊆ X → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hz' : ∀ T : Finset ℂ, T ⊆ Z → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hF : ∀ S ∈ F, (∀ z ∈ S, z ^ (n*d) = 1) ∧ Connected S ∧ 2 ≤ S.card ∧
      S.card ≤ t ∧ S.image (proj n d) = X ∧ S.image (proj d n) = Z) :
    F.card ≤ (N+1) ^ (6 * ⌊2 * δ * t⌋₊) := by
  apply le_trans _ (card_records hx hz _)
  apply le_trans _ (card_image_le (f := decode X Z))
  apply card_le_card
  intro S hS
  obtain ⟨hr, hs, hs2, hst, hX, hZ⟩ := hF S hS
  exact mem_decoded hn hd hc hδ hx' hz' hr hs hs2 hst hX hZ

theorem card_le (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d) (hδ : 0 ≤ δ)
    (ht : t ≤ N) (hx : X.card ≤ N) (hz : Z.card ≤ N)
    (hx' : ∀ T : Finset ℂ, T ⊆ X → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hz' : ∀ T : Finset ℂ, T ⊆ Z → (1 - δ) * (T.card : ℝ) ≤ rank T)
    (hF : ∀ S ∈ F, (∀ z ∈ S, z ^ (n*d) = 1) ∧ Connected S ∧ 2 ≤ S.card ∧
      S.card ≤ t ∧ S.image (proj n d) = X ∧ S.image (proj d n) = Z) :
    (F.card : ℝ) ≤ ((N : ℝ)+1) ^ (12 * δ * t) := by
  have hc' := Nat.cast_le (α := ℝ) |>.mpr
    (card_le_nat hn hd hc hδ ht hx hz hx' hz' hF)
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast] at hc'
  apply hc'.trans
  apply Real.rpow_le_rpow_of_exponent_le (by simp)
  have hfl := Nat.floor_le (show 0 ≤ 2 * δ * (t : ℝ) by positivity)
  rw [Nat.cast_mul]
  norm_num
  linarith

end Unity.RoughGlue
end
