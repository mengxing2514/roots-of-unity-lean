module

public import UnityRelations.RoughReference

@[expose] public section
namespace Unity.RoughPackets

open Finset
open scoped BigOperators Classical
noncomputable section

variable {X : Type} [DecidableEq X] (A : Finset X)

def sub (S : Finset X) : Finset ↥A := univ.filter (fun x => x.val ∈ S)

def positions {k : ℕ} {L : Type} (p : RoughRecords.Packet A L k) : Finset X :=
  p.1.val.map ⟨Subtype.val,Subtype.val_injective⟩

theorem sub_image (S : Finset X) (hS : S ⊆ A) :
    (sub A S).map ⟨Subtype.val,Subtype.val_injective⟩ = S := by
  ext x
  constructor
  · rintro hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ht).2
  · intro hx
    exact mem_map.mpr ⟨⟨x,hS hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem sub_card (S : Finset X) (hS : S ⊆ A) : (sub A S).card = S.card := by
  have h := congrArg Finset.card (sub_image A S hS)
  rwa [card_map] at h

omit [DecidableEq X] in
theorem positions_bound {k : ℕ} {L : Type} (p : RoughRecords.Packet A L k) :
    (positions A p).card ≤ k := by
  rw [positions,card_map]
  exact p.1.property

def setPacket (S : Finset X) (hS : S ⊆ A) {k : ℕ} (hk : S.card ≤ k) :
    RoughRecords.Packet A PUnit k :=
  ⟨⟨sub A S,(sub_card A S hS).trans_le hk⟩,fun _ => PUnit.unit⟩

@[simp] theorem set_positions (S : Finset X) (hS : S ⊆ A) {k : ℕ} (hk : S.card ≤ k) :
    positions A (setPacket A S hS hk) = S := sub_image A S hS

def coeffPacket (S : Finset X) (hS : S ⊆ A) {k : ℕ} (hk : S.card ≤ k) (K : ℕ)
    (c : X → ℤ) (hc : ∀ x, |c x| ≤ (K:ℤ)) :
    RoughRecords.Packet A (Fin (2*K+1)) k :=
  ⟨⟨sub A S,(sub_card A S hS).trans_le hk⟩,fun t => RoughReference.letter K (c t.val.val) (hc t.val.val)⟩

@[simp] theorem coeff_positions (S : Finset X) (hS : S ⊆ A) {k : ℕ} (hk : S.card ≤ k) (K : ℕ)
    (c : X → ℤ) (hc : ∀ x, |c x| ≤ (K:ℤ)) :
    positions A (coeffPacket A S hS hk K c hc) = S := sub_image A S hS

def coeffValue {k K : ℕ} (p : RoughRecords.Packet A (Fin (2*K+1)) k) (x : X) : ℤ :=
  if hx : x ∈ A then RoughReference.decode p ⟨x,hx⟩ else 0

theorem coeff_read (S : Finset X) (hS : S ⊆ A) {k : ℕ} (hk : S.card ≤ k) (K : ℕ)
    (c : X → ℤ) (hc : ∀ x, |c x| ≤ (K:ℤ)) (x : X) (hx : x∈S) :
    coeffValue A (coeffPacket A S hS hk K c hc) x = c x := by
  rw [coeffValue,dite_eq_left (hS hx)]
  unfold RoughReference.decode
  have h : (⟨x,hS hx⟩ : ↥A) ∈ (coeffPacket A S hS hk K c hc).1.val :=
    mem_filter.mpr ⟨mem_univ _,hx⟩
  rw [dite_eq_left h]
  exact RoughReference.letter_decode K (c x) (hc x)

end
end Unity.RoughPackets
