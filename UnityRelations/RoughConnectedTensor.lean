module

public import UnityRelations.RoughConnectedDefs
public import UnityRelations.ConjugateRows
import Mathlib.Tactic.Ring

/-!
Coprime cyclotomic coordinates may be transformed separately. Extend an
automorphism by the Chinese remainder theorem, then span all rational
linear maps using independence of the distinct embeddings.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughConnected
open Unity.FieldAxes Unity.ConjugateRows Module Submodule Finset

variable {n d : ℕ} {ι : Type} [Fintype ι]

private theorem lift_unit [NeZero n] [NeZero d] [NeZero (n * d)]
    (hc : n.Coprime d) (a : (ZMod n)ˣ) :
    ∃ u : (ZMod (n * d))ˣ, (u : ZMod (n * d)).val ≡ (a : ZMod n).val [MOD n] ∧
      (u : ZMod (n * d)).val ≡ 1 [MOD d] := by
  let t := Nat.chineseRemainder hc (a : ZMod n).val 1
  have hn : t.val.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one, t.property.1.gcd_eq]
    exact (ZMod.val_coe_unit_coprime a).gcd_eq_one
  have hd : t.val.Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one, t.property.2.gcd_eq, Nat.gcd_one_left]
  let u := ZMod.unitOfCoprime t.val (hn.mul_right hd)
  have h : (u : ZMod (n * d)).val ≡ t.val [MOD n * d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_val, ZMod.cast_id']
    rfl
  obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
  exact ⟨u, h₁.trans t.property.1, h₂.trans t.property.2⟩

/-- On the roots of a given order, every rational linear map is a complex
linear combination of the power maps indexed by units. -/
theorem expand_map [NeZero n] (L : ℂ →ₗ[ℚ] ℂ) :
    ∃ w : (ZMod n)ˣ → ℂ, ∀ x : ℂ, x ^ n = 1 →
      L x = ∑ a, w a * x ^ (a : ZMod n).val := by
  let _ : Module.Finite ℚ (F n) := Module.finite_of_finrank_pos
    (by rw [finrank_F (NeZero.pos n)]; exact Nat.totient_pos.mpr (NeZero.pos n))
  let f := fun a : (ZMod n)ˣ => (F n).val.comp (sigma a).toAlgHom
  let g := fun a => (f a).toLinearMap
  have hf : Function.Injective f := by
    intro a b h
    apply (aut n).injective
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext
    exact fun x => Subtype.ext (DFunLike.congr_fun h x)
  have hg : LinearIndependent ℂ g := (linearIndependent_algHom_toLinearMap ℚ (F n) ℂ).comp f hf
  have htop : span ℂ (Set.range g) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, finrank_linearMap_self, finrank_span_eq_card hg,
      ZMod.card_units_eq_totient, finrank_F (NeZero.pos n)]
  have hm : L.comp (F n).val.toLinearMap ∈ span ℂ (Set.range g) := by
    rw [htop]
    trivial
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  refine ⟨w, fun x hx => ?_⟩
  let u : F n := ⟨x, mem_F hx⟩
  have he := (LinearMap.congr_fun hw u).symm
  rw [LinearMap.sum_apply] at he
  apply he.trans
  apply Finset.sum_congr rfl
  intro a _
  change w a * (sigma a u : ℂ) = _
  rw [sigma_coe_root a (x := u) hx]

/-- Apply an arbitrary rational linear transformation to the left endpoint
of each product in a vanishing rational linear combination. -/
theorem tensor_sum (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    {x y : ι → ℂ} (hx : ∀ i, x i ^ n = 1) (hy : ∀ i, y i ^ d = 1)
    (c : ι → ℚ) (h : (∑ i, (c i : ℂ) * (x i * y i)) = 0) (L : ℂ →ₗ[ℚ] ℂ) :
    (∑ i, (c i : ℂ) * (L (x i) * y i)) = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (n * d) := ⟨(Nat.mul_pos hn hd).ne'⟩
  have hz (i) : (x i * y i) ^ (n * d) = 1 := by
    rw [mul_pow, pow_mul, hx, one_pow, one_mul, Nat.mul_comm, pow_mul, hy, one_pow]
  have he (a : (ZMod n)ˣ) : (∑ i, (c i : ℂ) * (x i ^ (a : ZMod n).val * y i)) = 0 := by
    obtain ⟨u, hu, hu'⟩ := lift_unit hc a
    have hs := Unity.ConjugateRows.sum_eq u (fun i => x i * y i) hz c (y := 0) h
    rw [map_zero, IntermediateField.coe_zero] at hs
    apply Eq.trans _ hs
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, pow_eq_pow_of_modEq hu (hx i), pow_eq_pow_of_modEq hu' (hy i), pow_one]
  obtain ⟨w, hw⟩ := expand_map (n := n) L
  calc
    _ = ∑ i, ∑ a : (ZMod n)ˣ, w a * ((c i : ℂ) * (x i ^ (a : ZMod n).val * y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hw _ (hx i), Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, he, mul_zero, Finset.sum_const_zero]

theorem tensor_sum_right (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    {x y : ι → ℂ} (hx : ∀ i, x i ^ n = 1) (hy : ∀ i, y i ^ d = 1)
    (c : ι → ℚ) (h : (∑ i, (c i : ℂ) * (x i * y i)) = 0) (L : ℂ →ₗ[ℚ] ℂ) :
    (∑ i, (c i : ℂ) * (x i * L (y i))) = 0 := by
  have h' : (∑ i, (c i : ℂ) * (y i * x i)) = 0 := by
    simpa only [mul_comm (x _) (y _)] using h
  simpa only [mul_comm (L _) (x _)] using tensor_sum hd hn hc.symm hy hx c h' L

end Unity.RoughConnected
