module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.Data.Nat.Squarefree

/-!
# A connected set on its exact set of primes
-/

@[expose] public section

noncomputable section
namespace Unity.RoughSplit
open Finset Unity.RoughConnected
open scoped Classical

def modulus (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

/-- The last condition ensures that every prime is actually used. -/
structure Valid (P : Finset ℕ) (S : Finset ℂ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  one : 1 ∈ S
  connected : Connected S
  root : ∀ z ∈ S, z ^ modulus P = 1
  used : ∀ p ∈ P, ∃ z ∈ S, z ^ (modulus P / p) ≠ 1

def left (P Q : Finset ℕ) (S : Finset ℂ) : Finset ℂ :=
  S.image (proj (modulus P) (modulus Q))

def right (P Q : Finset ℕ) (S : Finset ℂ) : Finset ℂ := left Q P S

theorem left_card_le (P Q : Finset ℕ) (S : Finset ℂ) : (left P Q S).card ≤ S.card :=
  card_image_le

theorem right_card_le (P Q : Finset ℕ) (S : Finset ℂ) : (right P Q S).card ≤ S.card :=
  left_card_le Q P S

variable {P Q : Finset ℕ} {S : Finset ℂ}

theorem Valid.card_pos (h : Valid P S) : 0 < S.card := Finset.card_pos.mpr ⟨1,h.one⟩

theorem Valid.nonempty (h : Valid P S) : S.Nonempty := ⟨1,h.one⟩

theorem Valid.card_two (h : Valid P S) (hp : P.Nonempty) : 2 ≤ S.card := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨z,hz,hz'⟩ := h.used p hp
  by_contra! hc
  have he := Finset.card_le_one.mp (show S.card ≤ 1 by omega) z hz 1 h.one
  exact hz' (by rw [he,one_pow])

end Unity.RoughSplit
end
