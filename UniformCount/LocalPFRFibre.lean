import UniformCount.LocalPFRSample
import UniformCount.DoubleMinor

/-! A pointwise count on the three-coset fibres controls the loss of dimension. -/

open Module Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

open DoubleMinor

local notation "𝔽" => ZMod 2

private theorem log_three_fourths : 5 * Real.log ((3 : ℝ) / 4) ≤ -2 * Real.log 2 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < (3/4)^5 * 2^2)
    (by norm_num : (3/4 : ℝ)^5 * 2^2 ≤ 1)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_one] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem bitLog_fibre {n b d : ℕ} (hn : 0 < n)
    (h : (n : ℝ) ≤ 2 ^ (2 * b) * (3/4) ^ d) :
    bitLog n ≤ 2 * (b : ℝ) - 2/5 * (d : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu := Real.log_le_log hn' h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat] at hu
  apply (div_le_iff₀ hl).mpr
  linarith only [hu, mul_le_mul_of_nonneg_left log_three_fourths (Nat.cast_nonneg d)]

variable {Ω ι R : Type} [Fintype ι] [Fintype R] {s : Finset Ω}
  (row : Ω → ι → R) (V : Submodule 𝔽 (ι → 𝔽))

omit [Fintype ι] [Fintype R] in
/-- The pointwise quotient observations define an element of the exact fibre. -/
theorem fibre_of_eq {u w : Scene Ω R} (he : L row V u = L row V w) :
    X row u - X row w ∈ V ∧ Y row u - Y row w ∈ V ∧
      X row u * Y row u - X row w * Y row w ∈ V := by
  have h : ∀ {a b : ι → 𝔽}, V.mkQ a = V.mkQ b → a - b ∈ V := by
    intro a b hq
    apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQ (a - b) = 0
    rw [map_sub, hq, sub_self]
  simp only [L, Prod.mk.injEq] at he
  exact ⟨h he.1, h he.2.1, h he.2.2⟩

def XY (w : Scene Ω R) := (X row w, Y row w)

theorem card_XY_le [DecidableEq ((ι → 𝔽) × (ι → 𝔽))] (s : Finset Ω) (w : Scene Ω R) :
    ((cell (sample R s) (L row V) w).image (XY row)).card ≤
      Nat.card (Fibre V (X row w) (Y row w) (X row w * Y row w)) := by
  let t := (cell (sample R s) (L row V) w).image (XY row)
  let F := Fibre V (X row w) (Y row w) (X row w * Y row w)
  let g : ↥t → F := fun p => ⟨p.1, by
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp p.property
    rw [← he]
    exact fibre_of_eq row V (mem_cell.mp hu).2⟩
  have h : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun x : F => x.val) he)
  have hc := Nat.card_le_card_of_injective g h
  rw [Nat.card_eq_fintype_card (α := ↥t), Fintype.card_coe] at hc
  exact hc

/-- Conditional entropy costs at least two fifths of a bit per common pivot. -/
theorem cond_XY_le (hs : s.Nonempty) {d : ℕ}
    (h : ∀ a b c, (Nat.card (Fibre V a b c) : ℝ) ≤
      2 ^ (2 * finrank 𝔽 V) * (3/4) ^ d) :
    cond (sample R s) (XY row) (L row V) ≤
      2 * (finrank 𝔽 V : ℝ) - 2/5 * (d : ℝ) := by
  apply (cond_le_mean_bitLog_image _ _ _).trans
  rw [← mean_const (sample_nonempty R hs) (2 * (finrank 𝔽 V : ℝ) - 2/5 * (d : ℝ))]
  apply mean_mono
  intro w hw
  let _ : DecidableEq ((ι → 𝔽) × (ι → 𝔽)) := fun a b => Classical.propDecidable (a = b)
  apply bitLog_fibre ((cell_nonempty (L row V) hw).image (XY row)).card_pos
  exact le_trans (Nat.cast_le.mpr (card_XY_le row V s w)) (h _ _ _)

omit [Fintype ι] in
theorem ent_XY_le (s : Finset Ω) :
    ent (sample R s) (XY row) ≤ 2 * ent (sample R s) (X row) := by
  have h := ent_pair_le_add (sample R s) (X row) (Y row)
  have he : ent (sample R s) (Y row) = ent (sample R s) (X row) := ent_Y row s id
  rw [he, ← two_mul] at h
  exact h

omit [Fintype ι] in
theorem cond_XY_ge (s : Finset Ω) :
    ent (sample R s) (XY row) - 4 * ent (sample R s) (fun w => V.mkQ (X row w)) ≤
      cond (sample R s) (XY row) (L row V) := by
  unfold cond
  apply sub_le_sub _ (ent_L_le row s V)
  exact ent_le_of_factors fun _ _ _ _ he => congrArg Prod.fst he

end
end UniformCount.LocalPFR
