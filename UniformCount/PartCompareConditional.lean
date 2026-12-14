import UniformCount.PartCompare

/-!
Partitions varying with two observations. Condition first on a joint
observation to freeze both partitions, then remove the surplus information
separately from the two residue costs.
-/

namespace UniformCount.Parts

open Finset
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι Ω : Type}

variable [Fintype ι] {α β γ : Type}

def mismatch (P Q : Parts ι) : ℝ :=
  ((P.parts \ Q.parts).card : ℝ) + (Q.parts \ P.parts).card

theorem compare_cond (s : Finset Ω) (X : Ω → ι → 𝔽)
    (P Q : Ω → Parts ι) (U : Ω → α) (V : Ω → β) (Z : Ω → γ)
    (hP : ∀ u ∈ s, ∀ v ∈ s, U u = U v → P u = P v)
    (hQ : ∀ u ∈ s, ∀ v ∈ s, V u = V v → Q u = Q v)
    (hU : ∀ u ∈ s, ∀ v ∈ s, Z u = Z v → U u = U v)
    (hV : ∀ u ∈ s, ∀ v ∈ s, Z u = Z v → V u = V v) :
    mean s (fun w => mismatch (P w) (Q w)) ≤ 3 *
      (mean s (fun w => ((P w).parts.card : ℝ)) + mean s (fun w => ((Q w).parts.card : ℝ)) -
        2 * (cond s X Z - cond s (fun w => (P w).res (X w)) U -
          cond s (fun w => (Q w).res (X w)) V)) := by
  let A (w : Ω) := (P w).res (X w)
  let B (w : Ω) := (Q w).res (X w)
  have point (w : Ω) (hw : w ∈ s) :
      mismatch (P w) (Q w) ≤ 3 *
        (((P w).parts.card : ℝ) + (Q w).parts.card -
          2 * (ent (cell s Z w) X - ent (cell s Z w) A - ent (cell s Z w) B)) := by
    have hA : ent (cell s Z w) A = ent (cell s Z w) (fun t => (P w).res (X t)) := by
      apply ent_congr
      intro t ht
      obtain ⟨hs, he⟩ := mem_cell.mp ht
      unfold A
      rw [hP t hs w hw (hU t hs w hw he)]
    have hB : ent (cell s Z w) B = ent (cell s Z w) (fun t => (Q w).res (X t)) := by
      apply ent_congr
      intro t ht
      obtain ⟨hs, he⟩ := mem_cell.mp ht
      unfold B
      rw [hQ t hs w hw (hV t hs w hw he)]
    rw [hA, hB]
    exact compare_bound _ _ _ _
  have avg := mean_mono point
  simp only [mean_const_mul, mean_add, mean_sub, ← cond_eq_mean] at avg
  have ha : cond s A Z ≤ cond s A U := cond_anti_of_factors hU
  have hb : cond s B Z ≤ cond s B V := cond_anti_of_factors hV
  unfold A B at *
  linarith

end

end UniformCount.Parts
