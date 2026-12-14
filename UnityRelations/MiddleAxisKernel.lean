module

public import UnityRelations.MiddleAxisRows

@[expose] public section

noncomputable section
namespace Unity.MiddleAxis

open Finset Unity.RoughConnected Unity.MiddleScan
open scoped Classical

open Unity.FieldAxes

variable {n p : ℕ} {u : Fin p → ℂ}

/-- For powers in their natural order, subtracting the last coefficient
leaves a polynomial below the degree of the minimal polynomial. -/
private theorem powers_kernel {w : ℂ} (hp : 1 < p) (hw : IsPrimitiveRoot w p)
    (hd : (minpoly (F n) w).natDegree = p - 1) (y : Fin p → F n)
    (hs : (∑ i, y i • w ^ i.val) = 0) : ∀ i j, y i = y j := by
  cases p with
  | zero => omega
  | succ q =>
    have hi : LinearIndependent (F n) (fun i : Fin q => w ^ i.val) := by
      have hq : (minpoly (F n) w).natDegree = q := hd
      rw [← hq]
      exact linearIndependent_pow w
    have hgeom : ∑ i : Fin (q+1), w ^ i.val = 0 :=
      (Fin.sum_univ_eq_sum_range (fun i => w ^ i) _).trans (hw.geom_sum_eq_zero hp)
    let c := y (Fin.last q)
    have hzero : ∑ i : Fin q, (y i.castSucc - c) • w ^ i.val = 0 := by
      have h : ∑ i, (y i - c) • w ^ i.val = 0 := by
        simp only [sub_smul, sum_sub_distrib, hs, ← Finset.smul_sum, hgeom, smul_zero, sub_zero]
      rw [Fin.sum_univ_castSucc] at h
      simpa only [c, Fin.val_castSucc, sub_self, zero_smul, add_zero] using h
    have hall (i : Fin (q+1)) : y i = c := by
      refine Fin.lastCases ?_ ?_ i
      · rfl
      · exact fun j => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hi _ hzero) j)
    exact fun i j => (hall i).trans (hall j).symm

theorem kernel (hp : p.Prime) (hn : 0 < n) (hc : p.Coprime n)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) (y : Fin p → F n)
    (hs : (∑ i, y i • u i) = 0) : ∀ i j, y i = y j := by
  let w := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  have hd : (minpoly (F n) w).natDegree = p - 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
    have hr := relative_degree (E := ⊥) (c := n) (M := n.lcm p)
      (by simp) hn hp.pos (dvd_refl n) (dvd_refl _) hw
    rw [K, bot_sup_eq, hc.symm.lcm_eq_mul, Nat.totient_mul hc.symm, Nat.totient_prime hp] at hr
    exact hr
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e, he⟩ := enumerate hw hu hi
  have hsum : ∑ i : Fin p, y (e.symm i) • w ^ i.val = 0 := by
    rw [← Equiv.sum_comp e]
    simpa only [he, e.symm_apply_apply] using hs
  intro i j
  simpa only [e.symm_apply_apply] using
    powers_kernel hp.one_lt hw hd (fun l => y (e.symm l)) hsum (e i) (e j)

/-- A single choice of rational maps works simultaneously for all coefficients in
the lower cyclotomic field.  Extend the right inverse from the image to all of ℂ. -/
theorem difference_maps [NeZero p] (hp : p.Prime) (hn : 0 < n) (hc : p.Coprime n)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) :
    ∃ A : Fin p → (ℂ →ₗ[ℚ] ℂ), A 0 = 0 ∧ ∀ (y : Fin p → ℂ), (∀ i, y i ∈ F n) →
      ∀ j, A j (∑ i, u i * y i) = y j - y 0 := by
  let f := (Fintype.linearCombination (F n) u).restrictScalars ℚ
  have hf (c : Fin p → F n) : f c = ∑ i, c i • u i :=
    Fintype.linearCombination_apply _ _ _
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨T, hT⟩ := r.exists_extend
  have hfix (c : Fin p → F n) : f (T (f c)) = f c := by
    have he : T (f c) = r (f.rangeRestrict c) := LinearMap.congr_fun hT (f.rangeRestrict c)
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict c))
  let g (j : Fin p) := (F n).val.toLinearMap.comp
    (LinearMap.proj j : (Fin p → F n) →ₗ[ℚ] F n)
  refine ⟨fun j => (g j - g 0).comp T, by simp, ?_⟩
  intro y hy j
  let c : Fin p → F n := fun i => ⟨y i,hy i⟩
  have hc' : (∑ i, u i * y i) = f c := by
    rw [hf]
    simp only [IntermediateField.smul_def, smul_eq_mul, c, mul_comm]
  have hz : f (T (f c) - c) = 0 := by rw [map_sub, hfix, sub_self]
  rw [hf] at hz
  have he := kernel hp hn hc hu hi _ hz j 0
  change T (f c) j - c j = T (f c) 0 - c 0 at he
  rw [hc']
  have hd : T (f c) j - T (f c) 0 = c j - c 0 := by
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact he
  exact congrArg (fun x : F n => (x : ℂ)) hd

end Unity.MiddleAxis
end
