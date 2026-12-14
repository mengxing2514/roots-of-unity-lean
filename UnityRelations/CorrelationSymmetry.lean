module

public import UnityRelations.CorrelationBound
public import UnityRelations.CorrelationSuper
public import UnityRelations.AxisRankDefs

/-!
# The submodule bound for the actual signed geometric law
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Module Submodule
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

/-- A permutation preserving the label weights induces a symmetry
of the mass function. -/
theorem F_symmetry (a : ι → G) (t : ι → ℝ) (T : G ≃ₗ[ℤ] G) (e : Equiv.Perm ι)
    (ha : ∀ i, T (a i) = a (e i)) (ht : ∀ i, t (e i) = t i) (x : G) :
    F a t (T x) = F a t x := by
  let q : Equiv.Perm (Config ι) := Equiv.arrowCongr e (Equiv.refl (ℕ × ℕ))
  have hq (u : Config ι) (i : ι) : q u (e i) = u i := by
    change u (e.symm (e i)) = u i
    rw [e.symm_apply_apply]
  have hv (u : Config ι) : value a (q u) = T (value a u) := by
    unfold value
    rw [← Equiv.sum_comp e]
    simp only [hq,map_sum,map_zsmul,ha]
  have hw (u : Config ι) : weight t (q u) = weight t u := by
    unfold weight
    rw [← Equiv.prod_comp e]
    simp only [hq,ht]
  unfold F
  rw [← q.tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [hv,hw,T.injective.eq_iff]

theorem f_symmetry (a : ι → G) (t : ι → ℝ) (T : G ≃ₗ[ℤ] G) (e : Equiv.Perm ι)
    (ha : ∀ i, T (a i) = a (e i)) (ht : ∀ i, t (e i) = t i) (x : G) :
    f a t (T x) = f a t x := by
  unfold f
  rw [F_symmetry a t T e ha ht]

theorem logMass_super_f (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) {r : ℕ} (hr : 0 < r) (V W : Submodule ℤ G)
    (hv : saturation V = V) (hw : saturation W = W) :
    logMass (fun x => f a t x ^ r) V + logMass (fun x => f a t x ^ r) W ≤
      logMass (fun x => f a t x ^ r) (V ⊔ W) + logMass (fun x => f a t x ^ r) (V ⊓ W) := by
  have hsat (x : G) (hx : x+x ∈ V.toAddSubgroup ⊓ W.toAddSubgroup) :
      x ∈ V.toAddSubgroup ⊓ W.toAddSubgroup := by
    change x ∈ V ∧ x ∈ W
    rw [← hv, ← hw]
    exact ⟨saturation_double _ x (by rw [hv]; exact hx.1),
      saturation_double _ x (by rw [hw]; exact hx.2)⟩
  have h := log_mass_super a ht hlt hd V.toAddSubgroup W.toAddSubgroup hsat hr
  rw [← Submodule.sup_toAddSubgroup] at h
  exact h

/-- Every positive integral power of the signed geometric law obeys
the rank bound supplied by the symmetries of the labels. -/
theorem axisRank_mass_bound [Module.Finite ℤ G] (a : ι → G) (ht : ∀ i, 0 ≤ t i)
    (hlt : ∀ i, t i < 1) (hd : Doubles G) {d : ℕ} (hdim : 0 < d)
    (haxis : AxisRank a t d) {r : ℕ} (hr : 0 < r) {M : ℝ}
    (hM : (∑' x, f a t x ^ r) ≤ M) (V : Submodule ℤ G) :
    (∑' x : V, f a t x ^ r) ≤ Real.exp (Real.log M / d * finrank ℤ V) := by
  let K := {z : (G ≃ₗ[ℤ] G) × Equiv.Perm ι //
    (∀ i, z.1 (a i) = a (z.2 i)) ∧ (∀ i, t (z.2 i) = t i)}
  let σ := fun z : K => z.val.1
  refine submodule_mass_bound σ (fun x => pow_nonneg (f_nonneg a ht x) r)
    (summable_pow_f a ht hlt hr) (by rw [f_zero a ht hlt, one_pow])
    ?_ hdim ?_ hM (logMass_super_f a ht hlt hd hr) V
  · intro z x
    exact congrArg (fun u : ℝ => u^r)
      (f_symmetry a t (σ z) z.val.2 z.property.1 z.property.2 x)
  · intro U hU hfix
    refine haxis U hU fun T e ha he x hx => ?_
    let z : K := ⟨(T,e),ha,he⟩
    exact (hfix z).le (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

end Unity.Correlation
end
