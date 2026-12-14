module

public import UnityRelations.MarkedExtra
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! From the singleton through the prime 23, with the six extra input
families used only at the prime 7. -/
noncomputable section
namespace Unity.Marked

open Polynomial

/-- Actual words, all with order dividing the product of the primes through 23. -/
def through23 (E : Fin 6 → Extra 30)
    (hinj : Function.Injective (fun i => Complex.normSq (E i).β))
    (hne : ∀ i, Complex.normSq (E i).β ≠ 1) : Family 223092870 :=
  let F₃ := step (d := 2) start (by decide) ⟨1, rfl⟩ (by decide) (by decide)
  let F₅ := step (d := 4) F₃ (by decide) ⟨3, rfl⟩ (by decide) (by decide)
  let F₇ := stepExtra F₅ E hinj hne
  let F₁₁ := step (d := 10) F₇ (by decide) ⟨105, rfl⟩ (by decide) (by decide)
  let F₁₃ := step (d := 12) F₁₁ (by decide) ⟨1155, rfl⟩ (by decide) (by decide)
  let F₁₇ := step (d := 16) F₁₃ (by decide) ⟨15015, rfl⟩ (by decide) (by decide)
  let F₁₉ := step (d := 18) F₁₇ (by decide) ⟨255255, rfl⟩ (by decide) (by decide)
  step (d := 22) F₁₉ (by decide) ⟨4849845, rfl⟩ (by decide) (by decide)

private theorem six_terms (A B : Polynomial ℚ) :
    (∑ i : Fin 6, if i.val < 2 then A else B) = 2 * A + 4 * B := by
  simp [Fin.sum_univ_succ]
  ring

theorem poly_through23 (E : Fin 6 → Extra 30)
    (hinj : Function.Injective (fun i => Complex.normSq (E i).β))
    (hne : ∀ i, Complex.normSq (E i).β ≠ 1)
    (H₁ H₂ B₁ B₂ : Polynomial ℚ)
    (hH : ∀ i, weight (E i).words = if i.val < 2 then H₁ else H₂)
    (hB : ∀ i, weight (blocked (E i).words) = if i.val < 2 then B₁ else B₂) :
    poly (through23 E hinj hne) =
      let P := update (update X 2) 4
      let Q := update P 6 + 2 * bonus H₁ B₁ + 4 * bonus H₂ B₂
      update (update (update (update (update Q 10) 12) 16) 18) 22 := by
  have hsum : (∑ i, bonus (weight (E i).words) (weight (blocked (E i).words))) =
      2 * bonus H₁ B₁ + 4 * bonus H₂ B₂ := by
    rw [← six_terms]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH i, hB i]
    split <;> rfl
  unfold through23
  dsimp only
  erw [poly_step (n := 9699690) (d := 22), poly_step (n := 510510) (d := 18),
    poly_step (n := 30030) (d := 16), poly_step (n := 2310) (d := 12),
    poly_step (n := 210) (d := 10), poly_stepExtra,
    poly_step (n := 6) (d := 4), poly_step (n := 2) (d := 2), poly_start, hsum]
  rw [← add_assoc]

theorem mass_real {n : ℕ} (F : Family n)
    (h : 1 < (poly F).eval (20 / 59 : ℚ)) :
    1 < ∑ s ∈ F.words, (20 / 59 : ℝ) ^ s.card := by
  simp only [poly, weight, eval_finsetSum, eval_pow, eval_X] at h
  have hcast := (Rat.cast_lt (K := ℝ)).mpr h
  simpa only [Rat.cast_one, Rat.cast_sum, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hcast

end Unity.Marked
end
