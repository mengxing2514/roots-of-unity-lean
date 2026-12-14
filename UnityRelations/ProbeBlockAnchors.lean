module

public import UnityRelations.ProbeBlockPartition
public import UnityRelations.HeightEdgesBasic
public import Mathlib.NumberTheory.Primorial

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

open Unity.HeightEdges

/-- Each occupied packet keeps the absolute digits of its anchor. -/
def anchors (q : ℕ) : Finset (ℕ → ℂ) :=
  (Fintype.piFinset (fun p : Nat.primesLE q => roots p.val)).image
    (fun f p => if h : p ∈ Nat.primesLE q then f ⟨p,h⟩ else 1)

theorem card_anchors (q : ℕ) : (anchors q).card ≤ 4 ^ q := by
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  calc
    _ = ∏ p : Nat.primesLE q, p.val := by
      refine prod_congr rfl fun p _ => roots_card (Nat.mem_primesLE.mp p.property).2.pos
    _ = primorial q := by
      rw [primorial_eq_prod_primesLE]
      exact prod_attach _ (fun p => p)
    _ ≤ _ := primorial_le_four_pow q

theorem mem_anchors {m : ℕ} {x : ℂ} (hm : Squarefree m) (hz : x ^ m = 1) (q : ℕ) :
    suffixAt m q x ∈ anchors q := by
  refine mem_image.mpr ⟨fun p => suffixAt m q x p.val, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro p
    have hpr := (Nat.mem_primesLE.mp p.property).2
    rw [mem_roots hpr.pos, suffixAt]
    split
    · rename_i h
      exact proj_pow (coprime hm h.1) (by rwa [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp h.1).2.1])
    · exact one_pow _
  · funext p
    split
    · rfl
    · rename_i hp
      exact (ite_eq_right (fun h : p ∈ m.primeFactors ∧ p ≤ q =>
        hp (Nat.mem_primesLE.mpr ⟨h.2,(Nat.mem_primeFactors.mp h.1).1⟩)) :
        suffixAt m q x p = 1).symm

end Unity.ProbeBlock
end
