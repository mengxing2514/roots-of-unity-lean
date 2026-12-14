import UniformCount.LocalPFRChoice
import UniformCount.LocalPFRBlocks

/-!
Sum the node estimates. Only the single-mask distribution has to factor by
nodes. For the joint mask entropy, subadditivity gives the required direction.
-/

open Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

local notation "𝔽" => ZMod 2

variable {Ω ι R : Type} [Fintype R] {s : Finset Ω} (row : Ω → ι → R) (P : Parts ι)

def subrow (U : Finset ι) (w : Ω) (i : ↥U) : R := row w i.val

def localChoice (s : Finset Ω) (U : Finset ι) : Parts ↥U :=
  chooseParts (single R s) (mask (subrow row U))

theorem sum_singleK_le (hi : BlockIndependent (single R s) P (mask row)) :
    ∑ U ∈ P.parts, singleK (subrow row U) s ≤ singleK row s := by
  have h₁ : ent (single R s) (mask row) =
      ∑ U ∈ P.parts, ent (single R s) (mask (subrow row U)) := hi.ent_eq_sum
  have h₂ : ent (single R s ×ˢ single R s) (fun w => mask row w.1 + mask row w.2) =
      ∑ U ∈ P.parts, ent (single R s ×ˢ single R s)
        (fun w => mask (subrow row U) w.1 + mask (subrow row U) w.2) :=
    hi.add_copies.ent_eq_sum
  have h₃ : ent (sample R s) (XY row) ≤
      ∑ U ∈ P.parts, ent (sample R s) (XY (subrow row U)) :=
    ent_pair_le_sum (sample R s) P (X row) (Y row)
  unfold singleK doubling
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h₁, h₂]
  exact add_le_add_right (sub_le_sub_left h₃ _) _

/-- The refined partition inherits the same constants as each node. -/
theorem assembly (hs : s.Nonempty) (hi : BlockIndependent (single R s) P (mask row)) :
    let A := P.refine (localChoice row s)
    ent (single R s) (fun w => A.res (mask row w)) ≤ 160 * singleK row s ∧
      |(A.parts.card : ℝ) - ent (single R s) (mask row)| +
        ent (single R s) (fun w => A.res (mask row w)) ≤ 320 * singleK row s := by
  let Q := localChoice row s
  let A := P.refine Q
  let H := fun U => ent (single R s) (mask (subrow row U))
  let q := fun U => ent (single R s) (fun w => (Q U).res (mask (subrow row U) w))
  let r := fun U => ((Q U).parts.card : ℝ)
  let k := fun U => singleK (subrow row U) s
  let a := ent (single R s) (fun w => A.res (mask row w))
  have hq : a ≤ ∑ U ∈ P.parts, q U := ent_refine_le_sum (single R s) P Q (mask row)
  have hH : ent (single R s) (mask row) = ∑ U ∈ P.parts, H U := hi.ent_eq_sum
  have hr : (A.parts.card : ℝ) = ∑ U ∈ P.parts, r U := by
    unfold A r
    rw [P.card_refine Q, Nat.cast_sum]
  have hK : ∑ U ∈ P.parts, k U ≤ singleK row s := sum_singleK_le row P hi
  have hlocal (U : Finset ι) :
      q U ≤ 160 * k U ∧ |r U - H U| + q U ≤ 320 * k U :=
    chooseParts_spec (subrow row U) hs
  change a ≤ 160 * singleK row s ∧
    |(A.parts.card : ℝ) - ent (single R s) (mask row)| + a ≤ 320 * singleK row s
  refine ⟨?_, ?_⟩
  · refine hq.trans ((Finset.sum_le_sum (s := P.parts) (fun U _ => (hlocal U).1)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hK (by norm_num)
  · rw [hr, hH, ← Finset.sum_sub_distrib]
    apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) hq).trans
    rw [← Finset.sum_add_distrib]
    apply (Finset.sum_le_sum (s := P.parts) (fun U _ => (hlocal U).2)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hK (by norm_num)

end
end UniformCount.LocalPFR
