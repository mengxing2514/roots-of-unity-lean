import UniformCount.FiniteEntropyCode
import UniformCount.LocalPFRMeasure

/-!
Refining a coset label from V to W costs at most the dimension of V/W.
The extra information is one value of the quotient map restricted to V.
-/

namespace UniformCount.DoubleMinor

open Module
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {Ω G : Type} [AddCommGroup G] [Module 𝔽 G] [Finite G]

theorem ent_mkQ_le (s : Finset Ω) (X : Ω → G)
    {W V : Submodule 𝔽 G} (h : W ≤ V) :
    ent s (fun w => W.mkQ (X w)) ≤
      ent s (fun w => V.mkQ (X w)) + (finrank 𝔽 V : ℝ) - finrank 𝔽 W := by
  let f := W.mkQ.comp V.subtype
  have dims : finrank 𝔽 (LinearMap.range f) + finrank 𝔽 W = finrank 𝔽 V := by
    have hd := LinearMap.finrank_range_add_finrank_ker f
    have hk : LinearMap.ker f = W.comap V.subtype := by
      unfold f
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [hk, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at hd
    exact hd
  have reps : ∀ q : G ⧸ V, ∃ x, V.mkQ x = q := V.mkQ_surjective
  choose r hr using reps
  let coarse (w : Ω) := V.mkQ (X w)
  have diff_mem (w : Ω) : X w - r (coarse w) ∈ V :=
    (Submodule.Quotient.eq V).mp (hr (coarse w)).symm
  let code (w : Ω) : LinearMap.range f := f.rangeRestrict ⟨_, diff_mem w⟩
  have dec : ent s (fun w => W.mkQ (X w)) ≤ ent s (fun w => (coarse w, code w)) := by
    apply ent_le_of_factors
    intro u _ v _ he
    have hc : coarse u = coarse v := congrArg Prod.fst he
    have ht : W.mkQ (X u - r (coarse u)) = W.mkQ (X v - r (coarse v)) :=
      congrArg Subtype.val (show code u = code v from congrArg Prod.snd he)
    rw [map_sub, map_sub, hc] at ht
    exact sub_left_inj.mp ht
  have hcode : ent s code ≤ (finrank 𝔽 (LinearMap.range f) : ℝ) := by
    let _ := Fintype.ofFinite (LinearMap.range f)
    apply (ent_le_bitLog_image s code).trans
    apply (bitLog_mono (Finset.card_le_univ _)).trans
    rw [← Nat.card_eq_fintype_card, bitLog, LocalPFR.log_card,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have realDims : (finrank 𝔽 (LinearMap.range f) : ℝ) + finrank 𝔽 W = finrank 𝔽 V :=
    by exact_mod_cast dims
  apply (dec.trans (ent_pair_le_add s coarse code)).trans
  change ent s coarse + ent s code ≤ ent s coarse + _ - _
  linarith

end

end UniformCount.DoubleMinor
