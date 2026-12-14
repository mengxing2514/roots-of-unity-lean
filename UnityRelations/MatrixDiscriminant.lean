module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The finite CRT range and the rank-one slice occurring in the
discriminant of a rational tensor projector. The distinguished prime's
all-ones matrix is not made into a projector modulo that prime. -/

namespace Unity.MatrixDiscriminant

open Finset Matrix
open scoped BigOperators Classical
noncomputable section

section Tensor

variable {P : Type*} [Fintype P] [DecidableEq P] {D : P → Type*} [∀ p, Fintype (D p)]
  {K : Type*} [CommSemiring K]

def tensor (M : ∀ p, Matrix (D p) (D p) K) : Matrix (∀ p, D p) (∀ p, D p) K :=
  fun i j => ∏ p, M p (i p) (j p)

theorem tensor_mul (M N : ∀ p, Matrix (D p) (D p) K) :
    tensor M * tensor N = tensor (fun p => M p * N p) := by
  ext i j
  simp only [tensor, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => prod_mul_distrib.symm

omit [DecidableEq P] [(p : P) → Fintype (D p)] in
theorem tensor_one [∀ p, DecidableEq (D p)] :
    (tensor (fun p => (1 : Matrix (D p) (D p) K))) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tensor]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply, ite_eq_right h]
    exact prod_eq_zero (mem_univ p) (by simp [hp])

end Tensor

section CRT

variable {P I J : Type*} [Fintype P] [Fintype I] [Fintype J] (a : P → ℕ)

def reduction (M : Matrix I J ℤ) (z : J → ℤ) : ∀ p, I → ZMod (a p) :=
  fun p => (M.map (Int.castRingHom (ZMod (a p)))) *ᵥ (fun j => (z j : ZMod (a p)))

omit [Fintype I] in
/-- Pointwise independent residues can be lifted to one single integral
input vector by CRT and the surjectivity of the integer cast. -/
theorem range_reduction_eq (M : Matrix I J ℤ)
    (hcop : Pairwise fun p q => (a p).Coprime (a q)) :
    Set.range (reduction a M) = {x | ∀ p, x p ∈
      LinearMap.range (M.map (Int.castRingHom (ZMod (a p)))).mulVecLin} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    intro p
    exact ⟨fun j => (z j : ZMod (a p)), rfl⟩
  · intro hx
    choose u hu using hx
    let e := ZMod.prodEquivPi a hcop
    have hlift (j : J) : ∃ z : ℤ, ∀ p, (z : ZMod (a p)) = u p j := by
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective (e.symm (fun p => u p j))
      refine ⟨z, fun p => ?_⟩
      have hh : e (z : ZMod (∏ p, a p)) = (fun p => u p j) :=
        (congrArg e hz).trans (e.apply_symm_apply _)
      have H : (e (z : ZMod (∏ p, a p))) p = (z : ZMod (a p)) :=
        map_intCast ((Pi.evalRingHom (fun p => ZMod (a p)) p).comp e.toRingHom) z
      exact H.symm.trans (congrFun hh p)
    choose z hz using hlift
    refine ⟨z, funext fun p => ?_⟩
    simp only [reduction]
    rw [show (fun j => (z j : ZMod (a p))) = u p from funext (fun j => hz j p)]
    exact hu p

/-- The cardinality of an integral matrix image reduced at a squarefree
product is obtained from the ranks of its reductions modulo each prime. -/
theorem card_range_reduction (M : Matrix I J ℤ)
    (hcop : Pairwise fun p q => (a p).Coprime (a q)) (hp : ∀ p, (a p).Prime) :
    Nat.card (Set.range (reduction a M)) =
      ∏ p, (a p) ^ (M.map (Int.castRingHom (ZMod (a p)))).rank := by
  have (p : P) : Fact (Nat.Prime (a p)) := ⟨hp p⟩
  let T (p : P) := LinearMap.range (M.map (Int.castRingHom (ZMod (a p)))).mulVecLin
  let (p : P) := Fintype.ofFinite (T p)
  rw [range_reduction_eq a M hcop]
  let e : {x : ∀ p, I → ZMod (a p) // ∀ p, x p ∈ T p} ≃ (∀ p, T p) :=
    ⟨fun x p => ⟨x.1 p,x.2 p⟩, fun x => ⟨fun p => (x p).1, fun p => (x p).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply prod_congr rfl
  intro p _
  rw [Module.card_eq_pow_finrank (K := ZMod (a p)), ZMod.card]
  rfl

end CRT

section Slices

variable {K : Type*} [Field K] {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]

/-- Each nonzero diagonal entry produces one independent constant
column along the distinguished prime axis. -/
def rankOneSlices (w : B → K) : Matrix (I × B) (I × B) K :=
  fun i j => if i.2 = j.2 then w i.2 else 0

theorem rank_rankOneSlices (i₀ : I) (w : B → K) :
    (rankOneSlices w : Matrix (I × B) (I × B) K).rank =
      Fintype.card {b // w b ≠ 0} := by
  let G := {b // w b ≠ 0}
  let E : (G → K) →ₗ[K] (I × B → K) := {
    toFun := fun t i => if h : w i.2 ≠ 0 then t ⟨i.2,h⟩ else 0
    map_add' := fun f g => by funext i; by_cases h : w i.2 = 0 <;> simp [h]
    map_smul' := fun c f => by funext i; by_cases h : w i.2 = 0 <;> simp [h] }
  have inj : Function.Injective E := fun x y e => by
    funext b
    have h := congrFun e (i₀,b.1)
    simpa [E,b.2] using h
  have he (x : I × B → K) (i : I × B) :
      ((rankOneSlices w).mulVecLin x) i = w i.2 * ∑ j : I, x (j,i.2) := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rankOneSlices,
      Fintype.sum_prod_type, ite_mul, zero_mul]
    simp_rw [Fintype.sum_ite_eq, mul_sum]
  have hre : LinearMap.range (rankOneSlices w).mulVecLin = LinearMap.range E := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      use fun b => w b.1 * ∑ j : I, x (j,b.1)
      funext i
      rw [he]
      by_cases hi : w i.2 ≠ 0
      · simp [E,hi]
      · simp [E,not_ne_iff.mp hi]
    · rintro ⟨t, rfl⟩
      let x : I × B → K := fun j =>
        if j.1 = i₀ then if h : w j.2 ≠ 0 then (w j.2)⁻¹ * t ⟨j.2,h⟩ else 0 else 0
      use x
      funext i
      rw [he]
      by_cases hi : w i.2 = 0 <;> simp [x,E,hi]
  rw [Matrix.rank, hre, LinearMap.finrank_range_of_inj inj, Module.finrank_fintype_fun_eq_card]

end Slices

end
end Unity.MatrixDiscriminant
