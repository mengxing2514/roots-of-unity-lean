module

public import UnityRelations.CorrelationQuotient

/-!
# Supermodularity of subgroup masses

First add and subtract a pair of elements of two subgroups meeting only
at zero. For general subgroups one applies the same argument in the
quotient by the intersection.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

private def sumPair (A B : AddSubgroup G) (z : A × B) : ↥(A ⊔ B : AddSubgroup G) :=
  ⟨z.1.val + z.2.val, AddSubgroup.mem_sup.mpr
    ⟨z.1, z.1.property, z.2, z.2.property, rfl⟩⟩

private theorem sumPair_bijective (A B : AddSubgroup G) (hd : A ⊓ B = ⊥) :
    Function.Bijective (sumPair A B) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : a.val + b.val = c.val + d.val := congrArg Subtype.val h
    have hab : a.val - c.val = d.val - b.val := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact he.trans (add_comm _ _)
    have hmem : a.val - c.val ∈ A ⊓ B :=
      ⟨A.sub_mem a.property c.property, hab.symm ▸ B.sub_mem d.property b.property⟩
    rw [hd, AddSubgroup.mem_bot, sub_eq_zero] at hmem
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext (add_left_cancel (hmem ▸ he)))
  · intro z
    obtain ⟨a,ha,b,hb,h⟩ := AddSubgroup.mem_sup.mp z.property
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext h⟩

theorem mass_pair_disjoint (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) (A B : AddSubgroup G) (h : A ⊓ B = ⊥) :
    mass (F a t) A * mass (F a t) B ≤ mass (F a t) (A ⊔ B) * F a t 0 := by
  let e := Equiv.ofBijective (sumPair A B) (sumPair_bijective A B h)
  let e' := (Equiv.prodCongr (Equiv.refl A) (Equiv.neg B)).trans e
  have hs (D : AddSubgroup G) : HasSum (fun z : D => F a t z) (mass (F a t) D) :=
    ((summable_F a ht hlt).subtype (fun x => x ∈ D)).hasSum
  have hp := hasSum_pair (hs A) (hs B)
    (fun z => F_nonneg a ht z) (fun z => F_nonneg a ht z)
  have h₁ : HasSum (fun z : A × B => F a t (z.1.val + z.2.val)) (mass (F a t) (A ⊔ B)) :=
    e.hasSum_iff.mpr (hs (A ⊔ B))
  have h₂ : HasSum (fun z : A × B => F a t (z.1.val - z.2.val)) (mass (F a t) (A ⊔ B)) := by
    simp only [sub_eq_add_neg]
    exact e'.hasSum_iff.mpr (hs (A ⊔ B))
  have hl : HasSum (fun z : A × B => 2 * F a t z.1 * F a t z.2)
      (2 * (mass (F a t) A * mass (F a t) B)) := by
    simpa only [mul_assoc] using hp.mul_left 2
  have hi := hasSum_le (fun z : A × B => ginibre a ht hlt hd z.1 z.2)
    hl ((h₁.add h₂).mul_right (F a t 0))
  linarith

private theorem map_pair_disjoint (A B : AddSubgroup G) :
    A.map (QuotientAddGroup.mk' (A ⊓ B)) ⊓ B.map (QuotientAddGroup.mk' (A ⊓ B)) = ⊥ := by
  let p := QuotientAddGroup.mk' (A ⊓ B)
  have hk : p.ker = A ⊓ B := QuotientAddGroup.ker_mk' _
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (A ⊓ B) z
  have ha : x ∈ (A.map p).comap p := hz.1
  have hb : x ∈ (B.map p).comap p := hz.2
  rw [AddSubgroup.comap_map_eq_self (show p.ker ≤ A by rw [hk]; exact inf_le_left)] at ha
  rw [AddSubgroup.comap_map_eq_self (show p.ker ≤ B by rw [hk]; exact inf_le_right)] at hb
  exact AddSubgroup.mem_bot.mpr ((QuotientAddGroup.eq_zero_iff x).mpr ⟨ha,hb⟩)

/-- Multiplicative form of supermodularity. Only the intersection
needs to be closed under division by two. -/
theorem mass_super_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A B : AddSubgroup G) (hs : ∀ x : G, x + x ∈ A ⊓ B → x ∈ A ⊓ B) :
    mass (F a t) A * mass (F a t) B ≤
      mass (F a t) (A ⊔ B) * mass (F a t) (A ⊓ B) := by
  let p := QuotientAddGroup.mk' (A ⊓ B)
  have hk : p.ker = A ⊓ B := QuotientAddGroup.ker_mk' _
  have ha : p.ker ≤ A := hk.le.trans inf_le_left
  have hb : p.ker ≤ B := hk.le.trans inf_le_right
  have h := mass_pair_disjoint (p ∘ a) ht hlt (doubles_quotient _ hs)
    (A.map p) (B.map p) (map_pair_disjoint A B)
  rw [← AddSubgroup.map_sup, mass_map a ht hlt p A ha, mass_map a ht hlt p B hb,
      mass_map a ht hlt p (A ⊔ B) (ha.trans le_sup_left),
      F_quotient_zero a ht hlt (A ⊓ B)] at h
  exact h

end Unity.Correlation
end
