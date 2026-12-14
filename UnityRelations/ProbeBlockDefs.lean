module

public import UnityRelations.HeightUpperWords
public import UnityRelations.RoughConnectedDefs

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

/-- Digits through the packet size. The other entries are fixed to one. -/
def suffixAt (m q : ℕ) (x : ℂ) (p : ℕ) : ℂ :=
  if p ∈ m.primeFactors ∧ p ≤ q then proj p (m/p) x else 1

abbrev Record (s : ℕ) := Multiset (Fin s × ℕ × (ℕ → ℂ))

structure Trial (m : ℕ) {s : ℕ} (z : Fin s → ℂ) (c : Fin s → ℤ) where
  B : Fin s → Finset (Fin s)
  a : Fin s → Fin s
  self : ∀ i, i ∈ B i
  same : ∀ i j, j ∈ B i → B j = B i
  zero : ∀ i, (∑ j ∈ B i, (c j : ℂ) * z j) = 0
  anchor : ∀ i, a i ∈ B i
  a_same : ∀ i j, j ∈ B i → a j = a i
  minimal : ∀ i, ∀ u ⊆ B i, u.Nonempty → u ≠ B i → (∑ j ∈ u, (c j : ℂ) * z j) ≠ 0
  above : ∀ i j, j ∈ B i → ∀ p ∈ m.primeFactors, (B i).card < p →
    proj p (m/p) (z i) = proj p (m/p) (z j)

variable {s m : ℕ} {z z' : Fin s → ℂ} {c c' : Fin s → ℤ}

def Trial.entry (t : Trial m z c) (i : Fin s) : Fin s × ℕ × (ℕ → ℂ) :=
  (t.a i, (t.B i).card, suffixAt m (t.B i).card (z i))

def Trial.record (t : Trial m z c) : Record s := (univ : Finset (Fin s)).val.map t.entry

/-- Record pool for one trial with integer label budget n. -/
def Compressed (C : ℕ) : Prop :=
  ∀ (m H n s : ℕ), Squarefree m → (∀ p ∈ m.primeFactors, (C*H)^C ≤ p) → 1 ≤ H →
    ∃ S : Finset (Record s), S.card ≤ C^n ∧ ∀ (z : Fin s → ℂ) (c : Fin s → ℤ),
      Function.Injective z → (∀ i, z i ^ m = 1) → (∑ i, (c i : ℂ) * z i) = 0 →
      (∑ i, depth H (c i)) ≤ n → ∃ t : Trial m z c, t.record ∈ S

end Unity.ProbeBlock
end
