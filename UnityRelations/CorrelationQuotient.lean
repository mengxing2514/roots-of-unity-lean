module

public import UnityRelations.CorrelationGinibre
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Coset masses and the maximum at zero
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G H : Type*} [Fintype ι] [AddCommGroup G] [AddCommGroup H] {t : ι → ℝ}

theorem f_neg (a : ι → G) (t : ι → ℝ) (x : G) : f a t (-x) = f a t x := by
  unfold f
  rw [F_neg]

theorem value_map (π : G →+ H) (a : ι → G) (u : Config ι) :
    value (π ∘ a) u = π (value a u) := by
  simp [value,map_sum,map_zsmul]

theorem sum_event (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (P : G → Prop) :
    (∑' x : {x // P x}, F a t x) =
      ∑' u : Config ι, if P (value a u) then weight t u else 0 := by
  have h := (summable_restrict (summable_weight ht hlt)
    (fun u => P (value a u))).hasSum.tsum_fiberwise (value a)
  rw [← h.tsum_eq]
  refine (_root_.tsum_subtype {x | P x} (F a t)).trans ?_
  refine tsum_congr fun x => ?_
  have hmatch (u : ↑(value a ⁻¹' {x})) : value a u = x := u.property
  by_cases hx : P x
  · simp only [hmatch, hx, ite_true]
    rw [_root_.tsum_subtype]
    simp [F,Set.indicator,hx]
  · simp [hmatch,hx,Set.indicator]

theorem mass_comap (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (π : G →+ H) (A : AddSubgroup H) :
    mass (F (π ∘ a) t) A = mass (F a t) (A.comap π) := by
  unfold mass
  rw [sum_event (π ∘ a) ht hlt (fun x => x ∈ A),
    sum_event a ht hlt (fun x => x ∈ A.comap π)]
  simp [value_map]

theorem mass_map (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (π : G →+ H) (A : AddSubgroup G) (hA : π.ker ≤ A) :
    mass (F (π ∘ a) t) (A.map π) = mass (F a t) A := by
  rw [mass_comap a ht hlt, AddSubgroup.comap_map_eq_self hA]

/-- Pushing the signed law forward to a quotient sums each coset. -/
theorem F_quotient (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) (x : G) :
    F (QuotientAddGroup.mk' A ∘ a) t (QuotientAddGroup.mk' A x) =
      shiftMass (F a t) A x := by
  let p := QuotientAddGroup.mk' A
  let e : A ≃ {y : G // p y = p x} :=
    { toFun := fun z => ⟨x + z, ((QuotientAddGroup.mk'_eq_mk' A).mpr
        ⟨z,z.property,rfl⟩).symm⟩
      invFun := fun y => ⟨y.val - x, QuotientAddGroup.eq_iff_sub_mem.mp y.property⟩
      left_inv := by intro z; apply Subtype.ext; simp
      right_inv := by intro z; apply Subtype.ext; simp }
  unfold shiftMass
  have h : (∑' y : {y : G // p y = p x}, F a t y) = ∑' z : A, F a t (x + z) :=
    (e.tsum_eq (fun y => F a t y)).symm
  rw [← h, sum_event a ht hlt (fun y => p y = p x)]
  simp only [F,value_map,p]
  refine tsum_congr fun u => ?_
  by_cases hu : QuotientAddGroup.mk' A (value a u) = QuotientAddGroup.mk' A x <;>
    simp only [hu, ite_true, ite_false]

theorem F_quotient_zero (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) :
    F (QuotientAddGroup.mk' A ∘ a) t 0 = mass (F a t) A := by
  simpa [shiftMass,mass] using F_quotient a ht hlt A 0

/-- Quotient by a subgroup closed under division by two. -/
theorem doubles_quotient (A : AddSubgroup G) (hs : ∀ x : G, x + x ∈ A → x ∈ A) :
    Doubles (G ⧸ A) := by
  intro x y h
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective A x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective A y
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply hs
  dsimp only at h
  rw [← map_add, ← map_add] at h
  rw [sub_add_sub_comm]
  exact QuotientAddGroup.eq_iff_sub_mem.mp h

end Unity.Correlation
end
