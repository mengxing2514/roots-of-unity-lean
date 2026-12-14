module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Module Submodule
open scoped Classical
variable {G : Type*} [AddCommGroup G]

/-- The integer lattice points in the rational span of a submodule. -/
def saturation (V : Submodule ℤ G) : Submodule ℤ G where
  carrier := {x | ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ V}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨n*m,mul_ne_zero hn hm,?_⟩
    rw [smul_add, mul_smul, mul_comm n m, mul_smul]
    exact V.add_mem (V.smul_mem n hx) (V.smul_mem m hy)
  smul_mem' := by
    rintro b x ⟨n,hn,hx⟩
    exact ⟨n,hn,by rw [smul_comm]; exact V.smul_mem b hx⟩

theorem le_saturation (V : Submodule ℤ G) : V ≤ saturation V :=
  fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem saturation_idem (V : Submodule ℤ G) : saturation (saturation V) = saturation V := by
  refine le_antisymm ?_ (le_saturation _)
  rintro x ⟨m,hm,n,hn,hx⟩
  exact ⟨n*m,mul_ne_zero hn hm,by rwa [mul_smul]⟩

theorem saturation_double (V : Submodule ℤ G) (x : G) (hx : x+x ∈ saturation V) :
    x ∈ saturation V := by
  rw [← saturation_idem V]
  exact ⟨2,by decide,by simpa only [two_smul] using hx⟩

theorem saturation_map (V : Submodule ℤ G) (e : G ≃ₗ[ℤ] G) :
    saturation (V.map e.toLinearMap) = (saturation V).map e.toLinearMap := by
  ext x
  constructor
  · rintro ⟨n,hn,y,hy,he⟩
    refine ⟨e.symm x,⟨n,hn,?_⟩,e.apply_symm_apply x⟩
    change e y = n • x at he
    have h : n • e.symm x = y := by rw [← map_smul, ← he, e.symm_apply_apply]
    exact h.symm ▸ hy
  · rintro ⟨y,⟨n,hn,hy⟩,rfl⟩
    exact ⟨n,hn,n • y,hy,map_smul _ _ _⟩

variable [Module.Finite ℤ G]

/-- The dimension formula over the integers follows from rank-nullity
over a domain. -/
theorem finrank_sup_inf (V W : Submodule ℤ G) :
    finrank ℤ (V ⊔ W : Submodule ℤ G) + finrank ℤ (V ⊓ W : Submodule ℤ G) =
      finrank ℤ V + finrank ℤ W := by
  have h := Submodule.rank_sup_add_rank_inf_eq V W
  repeat rw [← Module.finrank_eq_rank] at h
  exact_mod_cast h

omit [Module.Finite ℤ G] in
private theorem finrank_comap {V W : Submodule ℤ G} (h : V ≤ W) :
    finrank ℤ (V.comap W.subtype) = finrank ℤ V := by
  rw [(W.equivSubtypeMap _).finrank_eq, map_comap_subtype, inf_eq_right.mpr h]

theorem finrank_saturation (V : Submodule ℤ G) :
    finrank ℤ (saturation V) = finrank ℤ V := by
  refine le_antisymm ?_ (Submodule.finrank_mono (le_saturation V))
  by_contra! h
  have h' := finrank_comap (le_saturation V)
  obtain ⟨x,hx⟩ := (V.comap (saturation V).subtype).exists_of_finrank_lt (h'.trans_lt h)
  obtain ⟨n,hn,hmem⟩ := x.property
  exact hx n hn hmem

/-- An inclusion of equal rank cannot enlarge a saturated submodule. -/
theorem eq_of_saturated {V W : Submodule ℤ G} (hV : saturation V = V)
    (h : V ≤ W) (he : finrank ℤ V = finrank ℤ W) : V = W := by
  let U := V.comap W.subtype
  have hdim : finrank ℤ (W ⧸ U) = 0 := by
    rw [Submodule.finrank_quotient, show finrank ℤ U = finrank ℤ V from finrank_comap h, he,
      Nat.sub_self]
  have hz : Module.rank ℤ (W ⧸ U) = 0 := by
    rw [← Module.finrank_eq_rank, hdim, Nat.cast_zero]
  refine le_antisymm h fun x hx => ?_
  obtain ⟨n,hn,heq⟩ := rank_eq_zero_iff.mp hz (U.mkQ ⟨x,hx⟩)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at heq
  rw [← hV]
  exact ⟨n,hn,heq⟩

omit [Module.Finite ℤ G] in
theorem finrank_map_symmetry (V : Submodule ℤ G) (e : G ≃ₗ[ℤ] G) :
    finrank ℤ (V.map e.toLinearMap) = finrank ℤ V :=
  (e.submoduleMap V).finrank_eq.symm

/-- Two distinct saturated translates force a rank increase in their sum. -/
theorem finrank_lt_sup_map {V : Submodule ℤ G} (hV : saturation V = V)
    (e : G ≃ₗ[ℤ] G) (hne : V.map e.toLinearMap ≠ V) :
    finrank ℤ V < finrank ℤ (V ⊔ V.map e.toLinearMap : Submodule ℤ G) := by
  have hW : saturation (V.map e.toLinearMap) = V.map e.toLinearMap := by
    rw [saturation_map, hV]
  apply lt_of_le_of_ne (Submodule.finrank_mono le_sup_left)
  intro he
  have hsub : V.map e.toLinearMap ≤ V :=
    (le_sup_right : V.map e.toLinearMap ≤ V ⊔ V.map e.toLinearMap).trans
      (eq_of_saturated hV le_sup_left he).symm.le
  exact hne (eq_of_saturated hW hsub (finrank_map_symmetry V e))

end Unity.Correlation
end
