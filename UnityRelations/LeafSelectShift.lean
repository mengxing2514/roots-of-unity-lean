module

public import UnityRelations.LeafSelectDefs
public import UnityRelations.LeafSelectFibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a point cost and obtaining collisions

The same finite family of samples witnesses positivity of the old and
the joint weight. The logarithmic cost therefore compares their actual
probability ratio with its value at the origin.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafSelect
open Unity.LeafBook Unity.LeafPotential Unity.LeafShift Unity.Correlation Finset Real
open scoped Classical

variable {α : Type} {H P r m j : ℕ} (U : Batch α H) (b : U.book.I → ℂ)

theorem joint_pos (hP : 2 ≤ P) {x : α} (hx : x ∈ U.s) :
    0 < F (joint U.book.a b) (t P) (U.book.x, form U.book b x) := by
  apply F_pos _ hP (U.book.c x)
  apply Prod.ext
  · simp [Prod.fst_sum, joint, (U.valid x hx).1]
  · simp [Prod.snd_sum, joint, form, zsmul_eq_mul]

theorem e_nonneg (hP : 2 ≤ P) {x : α} (hx : x ∈ U.s) : 0 ≤ e U b P x :=
  sub_nonneg.mpr (E_joint_ge U.book.a b hP (U.prob_pos hP) (joint_pos U b hP hx))

theorem choose_bucket (hP : 2 ≤ P) (hm : 0 < m) :
    ∃ T ⊆ U.s, T.Nonempty ∧ ∃ j : ℕ,
      (∀ x ∈ T, (j : ℝ) * m ≤ (P : ℝ) * e U b P x ∧
        (P : ℝ) * e U b P x ≤ ((j : ℝ) + 1) * m) ∧
      log (U.s.card : ℝ) ≤ log (T.card : ℝ) + (j + 1 : ℝ) := by
  let f (x : α) := ⌊P * e U b P x / m⌋₊
  obtain ⟨T, ht, hn, j, hj, hl⟩ := keep U.s U.ne f (fun a : ℕ => (a : ℝ) + 1) (bucket_cost _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨T, ht, hn, j, ?_, hl⟩
  intro x hx
  rw [← hj x hx]
  have he := e_nonneg U b hP (ht hx)
  exact ⟨(le_div_iff₀ hm').mp (Nat.floor_le (by positivity)),
    (div_le_iff₀ hm').mp (Nat.lt_floor_add_one _).le⟩

theorem collision {γ : Type} [Fintype γ] [Nonempty γ] (hr : 1 ≤ r)
    (f : γ → α) (hs : ∀ a, f a ∈ U.s)
    (he : ∀ a, (2 : ℝ)^r * e U b (2^r) (f a) ≤ ((j : ℝ) + 1) * m) :
    exp (-(delta U.book.a b (2^r) + 2 * ((j : ℝ) + 1) * m)) ≤
      LeafEnergy.collision (fun a => form U.book b (f a)) (2^r) := by
  let P := (2 : ℕ)^r
  let D := ((j : ℝ) + 1) * m / (2 : ℝ)^r
  have hP : 2 ≤ P := Batch.power_ge hr
  have hp := prob_zero_pos U.book.a b (t_nonneg hP) (t_lt_one hP)
  have hx := U.prob_pos hP
  have hv (a) : prob U.book.a b (t P) 0 0 * exp (-D) ≤
      prob U.book.a b (t P) U.book.x (form U.book b (f a)) := by
    have hxy := joint_pos U b hP (hs a)
    apply (Real.log_le_log_iff (mul_pos hp (Real.exp_pos _)) (div_pos hxy hx)).mp
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
    have he' : e U b P (f a) ≤ D := by
      unfold D
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2^r), mul_comm]
      exact he a
    unfold e at he'
    rw [E_joint_sub U.book.a b hP hx hxy] at he'
    change log (prob U.book.a b (t P) 0 0) + -D ≤
      log (prob U.book.a b (t P) U.book.x (form U.book b (f a)))
    linarith only [he']
  have hcol := LeafShift.collision_lower U.book.a b (t_nonneg hP) (t_lt_one hP) hx
    (fun a => form U.book b (f a)) hv r
  refine le_trans (le_of_eq ?_) hcol
  rw [← Real.exp_log hp, ← Real.exp_add]
  apply congrArg Real.exp
  change -(-log (prob U.book.a b (t P) 0 0) + 2 * ((j : ℝ) + 1) * m) = _
  have hxD : (2 : ℝ)^r * D = ((j : ℝ) + 1) * m := mul_div_cancel₀ _ (by positivity)
  linarith only [hxD]

end Unity.LeafSelect
end
