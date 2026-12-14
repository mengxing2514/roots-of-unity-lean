module

public import UnityRelations.RoughChain
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Unity.RoughCompose
open Finset Real
open scoped BigOperators
noncomputable section

theorem sigma_bound_exp {A : Type*} [Finite A] {B : A → Type*} [∀ a, Finite (B a)]
    {c d : ℝ} (hA : (Nat.card A : ℝ) ≤ exp c)
    (hB : ∀ a, (Nat.card (B a) : ℝ) ≤ exp d) :
    (Nat.card (Σ a, B a) : ℝ) ≤ exp (c+d) := by
  classical
  let := Fintype.ofFinite A
  let : ∀ a, Fintype (B a) := fun a => Fintype.ofFinite (B a)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum,exp_add]
  calc
    _ ≤ ∑ _ : A, exp d := sum_le_sum fun a _ => by
      simpa only [Nat.card_eq_fintype_card] using hB a
    _ = (Nat.card A:ℝ)* exp d := by simp [nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (exp_pos _).le

/-- An arbitrary finite alphabet suffices: retain only records which are
actually produced by the half-family. No properties are required of unused
records, and successor families may overlap. -/
theorem halfStep_of_encoding {X R : Type*} [Finite R]
    {ok : ℝ → Finset X → Prop} {x y cost : ℝ}
    (hR : (Nat.card R : ℝ) ≤ exp cost)
    (step : ∀ F, ok x F →
      ∃ (G : Finset X) (enc : G → R) (next : R → Finset X),
        F.card ≤ 2*G.card ∧ (∀ z : G, z.val ∈ next (enc z)) ∧
        ∀ z : G, ok y (next (enc z))) :
    RoughChain.HalfStep ok x y cost := by
  classical
  let := Fintype.ofFinite R
  apply RoughChain.halfStep_of_records (R := R)
  intro F hF
  obtain ⟨G,enc,next,hhalf,hcover,hnext⟩ := step F hF
  let I : Finset R := G.attach.image enc
  refine ⟨I,next,RoughChain.card_le_twice_sum_of_cover I next F G hhalf ?_,?_,?_⟩
  · intro z hz
    exact ⟨enc ⟨z,hz⟩,mem_image.mpr ⟨⟨z,hz⟩,mem_attach _ _,rfl⟩,hcover ⟨z,hz⟩⟩
  · intro r hr
    obtain ⟨z,_,rfl⟩ := mem_image.mp hr
    exact hnext z
  · have hc : (I.card : ℝ) ≤ Nat.card R := by rw [Nat.card_eq_fintype_card]; exact_mod_cast card_le_univ I
    exact hc.trans hR

end
end Unity.RoughCompose
