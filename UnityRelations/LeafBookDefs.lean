module

public import UnityRelations.MiddleScanDefs
public import UnityRelations.LeafShiftDefs

/-!
# Retaining linear information between successive rows

A book stores one variable per coefficient encountered so far, the joint
linear equations already imposed and one feasible assignment per sample.
The assignments themselves need not be determined by past observations.
A known value is a linear form with coefficients common to the samples.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafBook
open Finset Unity.MiddleScan
open scoped Classical

structure Book (α : Type) where
  I : Type
  [keys : Fintype I]
  G : Type
  [group : AddCommGroup G]
  [torsion : IsAddTorsionFree G]
  a : I → G
  x : G
  c : α → I → ℤ

attribute [instance] Book.keys Book.group Book.torsion

variable {α : Type} {H : ℕ} {s t : Finset α} {U V W : Book α}

def Book.size (U : Book α) := Fintype.card U.I

def Valid (H : ℕ) (s : Finset α) (U : Book α) : Prop :=
  ∀ w ∈ s, (∑ i, U.c w i • U.a i) = U.x ∧ ∀ i, (U.c w i).natAbs ≤ H

def Known (s : Finset α) (U : Book α) (f : α → ℂ) : Prop :=
  ∃ b : U.I → ℂ, ∀ w ∈ s, (∑ i, (U.c w i : ℂ) * b i) = f w

def Extends (s : Finset α) (U V : Book α) : Prop :=
  ∀ t ⊆ s, ∀ f : α → ℂ, Known t U f → Known t V f

abbrev Entry (α : Type) := ℂ × (α → ℤ)
abbrev Register (α : Type) := Multiset (Entry α)

def atSample (w : α) (z : Entry α) : Letter := (z.1, z.2 w)

def KnownRow (s : Finset α) (U : Book α) (L : α → Row) : Prop :=
  ∃ T : Register α, (∀ z ∈ T, Known s U (fun w => (z.2 w : ℂ))) ∧
    ∀ w ∈ s, T.map (atSample w) = L w

theorem Valid.mono (h : Valid H s U) (ht : t ⊆ s) : Valid H t U :=
  fun w hw => h w (ht hw)

theorem Known.mono {f : α → ℂ} (h : Known s U f) (ht : t ⊆ s) : Known t U f := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun w hw => hb w (ht hw)⟩

theorem Extends.refl (s : Finset α) (U : Book α) : Extends s U U :=
  fun _ _ _ h => h

theorem Extends.mono (h : Extends s U V) (ht : t ⊆ s) : Extends t U V :=
  fun _ h' => h _ (h'.trans ht)

theorem Extends.trans (h : Extends s U V) (h' : Extends s V W) : Extends s U W :=
  fun t ht f hf => h' t ht f (h t ht f hf)

theorem KnownRow.mono {L : α → Row} (h : KnownRow s U L) (ht : t ⊆ s) : KnownRow t U L := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T, fun z hz => (hT z hz).mono ht, fun w hw => he w (ht hw)⟩

theorem KnownRow.extend {L : α → Row} (h : KnownRow s U L) (he : Extends s U V) :
    KnownRow s V L := by
  obtain ⟨T, hT, ha⟩ := h
  exact ⟨T, fun z hz => he s (Subset.refl _) _ (hT z hz), ha⟩

theorem Known.zero (s : Finset α) (U : Book α) : Known s U (fun _ => 0) :=
  ⟨fun _ => 0, by simp⟩

theorem Known.neg {f : α → ℂ} (h : Known s U f) :
    Known s U (fun w => - f w) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨fun i => -b i, fun w hw => by simp only [mul_neg, sum_neg_distrib, hb w hw]⟩

theorem Known.add {f g : α → ℂ} (hf : Known s U f) (hg : Known s U g) :
    Known s U (fun w => f w + g w) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun i => a i + b i, fun w hw => by simp only [mul_add, sum_add_distrib, ha w hw, hb w hw]⟩

theorem Known.mul {f : α → ℂ} (hf : Known s U f) (z : ℂ) :
    Known s U (fun w => z * f w) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨fun i => b i * z, fun w hw => ?_⟩
  simp only [← mul_assoc, ← sum_mul, hb w hw, mul_comm (f w)]

theorem Known.sum {ι : Type} (T : Finset ι) (f : ι → α → ℂ)
    (h : ∀ i ∈ T, Known s U (f i)) : Known s U (fun w => ∑ i ∈ T, f i w) := by
  induction T using Finset.induction_on with
  | empty => simpa using Known.zero s U
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Unity.LeafBook
