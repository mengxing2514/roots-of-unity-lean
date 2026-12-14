module

public import UnityRelations.ProbeMapDefs
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Pairing the digits by a random reflection

For a prime number of digits, the reflections t − i suffice. A list
fixed by two distinct reflections is invariant under a nonzero
translation, hence constant. This gives the required failure bound
without counting all matchings.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Finset
open scoped Classical

variable {p : ℕ} [NeZero p]

/-- Orient each pair toward its smaller digit and omit fixed points. -/
def contrast (t i a : Fin p) : ℤ :=
  if a < t - a then (if i = a then 1 else 0) - (if i = t - a then 1 else 0) else 0

theorem contrast_bound (t i : Fin p) :
    ∑ a, (contrast t i a).natAbs ≤ 1 := by
  have hs (a : Fin p) (ha : a ≠ min i (t - i)) : contrast t i a = 0 := by
    by_cases hl : a < t - a
    · have h₁ : i ≠ a := by
        intro h
        subst i
        exact ha (min_eq_left hl.le).symm
      have h₂ : i ≠ t - a := by
        intro h
        subst i
        rw [sub_sub_cancel, min_eq_right hl.le] at ha
        exact ha rfl
      simp [contrast, hl, h₁, h₂]
    · simp [contrast, hl]
  rw [Finset.sum_eq_single_of_mem (min i (t - i)) (mem_univ _)
    (fun a _ ha => by rw [hs a ha, Int.natAbs_zero])]
  unfold contrast
  split_ifs <;> norm_num

private theorem constant_of_two {t u : Fin p} (hp : p.Prime) (htu : t ≠ u)
    {W : Fin p → ℂ} (ht : ∀ i, W i = W (t - i)) (hu : ∀ i, W i = W (u - i)) :
    ∀ i j, W i = W j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have step (i : Fin p) : W (i + (t - u)) = W i := by
    rw [show i + (t - u) = t - (u - i) by abel, ← ht, ← hu]
  have many (i : Fin p) (n : ℕ) : W (i + n • (t - u)) = W i := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, step, ih]
  intro i j
  let e := ZMod.finEquiv p
  let q := e (j - i) / e (t - u)
  have he : e (t - u) ≠ 0 := by rw [map_ne_zero_iff e e.injective]; exact sub_ne_zero.mpr htu
  have hq : q.val • (t - u) = j - i := by
    apply e.injective
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ he
  simpa only [hq, show i + (j - i) = j by abel] using (many i q.val).symm

private theorem symmetric {t : Fin p} {W : Fin p → ℂ}
    (h : ¬∃ a, a < t - a ∧ W a ≠ W (t - a)) :
    ∀ i, W i = W (t - i) := by
  push Not at h
  intro i
  rcases lt_trichotomy i (t - i) with hl | he | hg
  · exact h i hl
  · exact congrArg W he
  · have hr := h (t - i) (by rwa [sub_sub_cancel])
    rwa [sub_sub_cancel, eq_comm] at hr

theorem many_contrasts (hp : p.Prime) (W : Fin p → ℂ) (hw : ¬∀ i j, W i = W j) :
    p - 1 ≤ (univ.filter fun t : Fin p => ∃ a, a < t - a ∧ W a ≠ W (t - a)).card := by
  let G := fun t : Fin p => ∃ a, a < t - a ∧ W a ≠ W (t - a)
  have hb : (univ.filter fun t => ¬G t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    by_contra h
    exact hw (constant_of_two hp h (symmetric (mem_filter.mp ht).2)
      (symmetric (mem_filter.mp hu).2))
  have he := (univ : Finset (Fin p)).card_filter_add_card_filter_not G
  rw [card_univ, Fintype.card_fin] at he
  change p - 1 ≤ (univ.filter G).card
  omega

end Unity.ProbeMap
end
