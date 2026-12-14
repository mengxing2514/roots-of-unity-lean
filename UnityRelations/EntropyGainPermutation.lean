module

public import UnityRelations.EntropyGainObservation
public import Mathlib.Logic.Equiv.Basic

/-! Entry marginals under row and column permutations. A weighted finite
parameter set can be used directly whenever its matrix map is injective. -/

@[expose] public section

noncomputable section

open Finset

namespace Unity.EntropyGain

variable {Ω G : Type*} {q : ℕ}

def MatrixSymmetry (S : Finset Ω) (p : Ω → ℝ) (Z : Ω → Fin q → Fin q → G) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin q), ∀ x ∈ S, ∃ y ∈ S,
    p y = p x ∧ ∀ i j, Z y i j = Z x (σ i) (τ j)

/-- The involution exchanging a specified cell with the reference cell
preserves all tests on the value of the cell. -/
theorem matrix_mean (i₀ : Fin q) (S : Finset Ω) (p : Ω → ℝ)
    (Z : Ω → Fin q → Fin q → G) (inj : Set.InjOn Z S) (perm : MatrixSymmetry S p Z)
    (c : G → ℝ) (i j : Fin q) :
    mean S p (fun x => c (Z x i j)) = mean S p (fun x => c (Z x i₀ i₀)) := by
  let σ := Equiv.swap i₀ i
  let τ := Equiv.swap i₀ j
  let k (x : Ω) (hx : x ∈ S) := Classical.choose (perm σ τ x hx)
  have spec (x : Ω) (hx : x ∈ S) :
      k x hx ∈ S ∧ p (k x hx) = p x ∧ ∀ u v, Z (k x hx) u v = Z x (σ u) (τ v) :=
    Classical.choose_spec (perm σ τ x hx)
  have kh (x : Ω) (hx : x ∈ S) := (spec x hx).1
  have inv (x : Ω) (hx : x ∈ S) : k (k x hx) (kh x hx) = x := by
    refine inj (kh (k x hx) (kh x hx)) hx ?_
    funext u v
    rw [(spec (k x hx) (kh x hx)).2.2, (spec x hx).2.2]
    simp [σ, τ]
  unfold mean
  refine sum_bij' k k kh kh inv inv ?_
  intro x hx
  change p x * c (Z x i j) = p (k x hx) * c (Z (k x hx) i₀ i₀)
  rw [(spec x hx).2.1, (spec x hx).2.2]
  simp [σ, τ]

theorem matrix_obs (i₀ : Fin q) (S : Finset Ω) (p : Ω → ℝ)
    (Z : Ω → Fin q → Fin q → G) (inj : Set.InjOn Z S) (perm : MatrixSymmetry S p Z)
    (i j : Fin q) : obs S p (fun x => Z x i j) = obs S p (fun x => Z x i₀ i₀) :=
  obs_transport (fun c => matrix_mean i₀ S p Z inj perm c i j)

end Unity.EntropyGain
