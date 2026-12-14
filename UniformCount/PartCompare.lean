import UniformCount.PartCompareCoarse
import UniformCount.FiniteEntropy

/-!
An entropy estimate for comparing any two fixed partitions. For fixed
residues, differences of two masks are constant on the common coarsening;
one representative bit from each of its parts recovers the entire mask.
-/

namespace UniformCount.Parts

open Finset
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι Ω : Type}

variable [Fintype ι]

private def signature (P Q : Parts ι) (i : ι) :
    ∀ x y : ι → 𝔽, P.res x = P.res y → Q.res x = Q.res y → 𝔽 :=
  fun x y _ _ => x i - y i

def commonCoarse (P Q : Parts ι) : Parts ι :=
  ofFun (signature P Q)

omit [Fintype ι] in
private theorem diff_agrees {P : Parts ι} {x y : ι → 𝔽}
    (h : P.res x = P.res y) {i j : ι} (he : P.piece i = P.piece j) :
    x i - y i = x j - y j := by
  calc
    _ = (x i - x j) + (x j - y i) := by ring
    _ = _ := by rw [(P.res_eq_iff x y).mp h i j he]; ring

theorem refines_commonCoarse (P Q : Parts ι) :
    P.Refines (commonCoarse P Q) ∧ Q.Refines (commonCoarse P Q) := by
  constructor
  · intro i j h
    apply (piece_ofFun_iff _ _ _).mpr
    funext x y hp _
    exact diff_agrees hp h
  · intro i j h
    apply (piece_ofFun_iff _ _ _).mpr
    funext x y _ hq
    exact diff_agrees hq h

private def representative (R : Parts ι) (t : R.parts) : ι :=
  (R.nonempty _ t.property).choose

omit [Fintype ι] in
private theorem rep_in (R : Parts ι) (t : R.parts) : representative R t ∈ t.val :=
  (R.nonempty _ t.property).choose_spec

private def extra (R : Parts ι) (x : ι → 𝔽) : R.parts → 𝔽 :=
  fun t => x (representative R t)

private theorem res_pair_decodes {P Q : Parts ι} {x y : ι → 𝔽}
    (hp : P.res x = P.res y) (hq : Q.res x = Q.res y)
    (he : extra (commonCoarse P Q) x = extra (commonCoarse P Q) y) : x = y := by
  let R := commonCoarse P Q
  funext i
  let t : R.parts := ⟨R.piece i, R.piece_mem i⟩
  have hr : R.piece i = R.piece (representative R t) :=
    (R.piece_eq_of_mem t.property (rep_in R t)).symm
  have hs : signature P Q i = signature P Q (representative R t) :=
    (piece_ofFun_iff _ _ _).mp hr
  have hd : x i - y i = x (representative R t) - y (representative R t) :=
    congrFun (congrFun (congrFun (congrFun hs x) y) hp) hq
  exact sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr (congrFun he t)))

theorem ent_le_res_pair (P Q : Parts ι) (s : Finset Ω) (X : Ω → ι → 𝔽) :
    ent s X ≤ ent s (fun w => P.res (X w)) + ent s (fun w => Q.res (X w)) +
      (commonCoarse P Q).parts.card := by
  let R := commonCoarse P Q
  let Y (w : Ω) := (P.res (X w), Q.res (X w))
  let Z (w : Ω) := extra R (X w)
  have cost : ent s Z ≤ (R.parts.card : ℝ) := by
    apply (ent_le_bitLog_image s Z).trans
    apply (bitLog_mono (Finset.card_le_univ _)).trans
    rw [Fintype.card_fun, Fintype.card_coe, ZMod.card, bitLog,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have decode : ent s X ≤ ent s (fun w => (Y w, Z w)) := by
    apply ent_le_of_factors
    intro u _ v _ he
    exact res_pair_decodes (P := P) (Q := Q) (congrArg (fun p => p.1.1) he)
      (congrArg (fun p => p.1.2) he) (congrArg Prod.snd he)
  exact (decode.trans (ent_pair_le_add s Y Z)).trans
    (add_le_add (ent_pair_le_add s _ _) cost)

theorem compare_bound (P Q : Parts ι) (s : Finset Ω) (X : Ω → ι → 𝔽) :
    ((P.parts \ Q.parts).card : ℝ) + (Q.parts \ P.parts).card ≤
      3 * ((P.parts.card : ℝ) + Q.parts.card -
        2 * (ent s X - ent s (fun w => P.res (X w)) - ent s (fun w => Q.res (X w)))) := by
  obtain ⟨hp, hq⟩ := refines_commonCoarse P Q
  have h : ((P.parts \ Q.parts).card : ℝ) + (Q.parts \ P.parts).card +
        6 * (commonCoarse P Q).parts.card ≤ 3 * ((P.parts.card : ℝ) + Q.parts.card) :=
    by exact_mod_cast unmatched_le hp hq
  linarith [ent_le_res_pair P Q s X]

end

end UniformCount.Parts
