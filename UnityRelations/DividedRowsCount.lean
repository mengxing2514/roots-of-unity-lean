module

public import UnityRelations.DividedRowsDefs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Choose

/-!
# Counting points separated by polynomials

Pad each monomial with copies of an extra symbol to obtain a multiset of
exactly the allowed degree. Evaluating at the points shows that their
separating polynomials are independent.
-/

@[expose] public section
noncomputable section

namespace Unity.DividedRows
open MvPolynomial Module

variable {α : Type*} {u D : ℕ} {F : Finset α} {Y Z : α → Fin u → ℂ}

private def pad (D : ℕ) (n : {e : Var u →₀ ℕ | e.sum (fun _ k => k) ≤ D}) :
    Sym (Option (Var u)) D :=
  ⟨(Finsupp.toMultiset n.val).map some +
    Multiset.replicate (D - (Finsupp.toMultiset n.val).card) none, by
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
        Finsupp.card_toMultiset]
      exact Nat.add_sub_of_le n.property⟩

private theorem pad_injective (D : ℕ) : Function.Injective (pad (u := u) D) := by
  intro n m h
  apply Subtype.ext
  ext i
  have hc := congrArg (fun t : Sym (Option (Var u)) D => t.val.count (some i)) h
  simpa only [pad, Multiset.count_add,
    Multiset.count_map_eq_count' _ _ (Option.some_injective (Var u)),
    Finsupp.count_toMultiset, Multiset.count_replicate, reduceCtorEq, ↓reduceIte,
    add_zero] using hc

theorem finrank_bound (u D : ℕ) :
    finrank ℂ (restrictTotalDegree (Var u) ℂ D) ≤ (D + 2*u).choose (2*u) := by
  classical
  let S : Set (Var u →₀ ℕ) := {e | e.sum (fun _ k => k) ≤ D}
  let _ : Fintype S := Fintype.ofInjective _ (pad_injective (u := u) D)
  change finrank ℂ (restrictSupport ℂ S) ≤ _
  rw [finrank_eq_card_basis (basisRestrictSupport ℂ S)]
  apply (Fintype.card_le_of_injective _ (pad_injective (u := u) D)).trans
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.add_right_comm _ 1,
    Nat.add_sub_cancel, Nat.add_comm (2 * u), Nat.choose_symm_add]

theorem card_le_of_separator (h : ∀ x ∈ F, Separator F Y Z D x) :
    F.card ≤ (D + 2*u).choose (2*u) := by
  classical
  have hs : ∀ x : F, ∃ p : MvPolynomial (Var u) ℂ, p.totalDegree ≤ D ∧
      eval (point Y Z x.val) p ≠ 0 ∧
      ∀ y ∈ F, y ≠ x.val → eval (point Y Z y) p = 0 :=
    fun x => h x x.property
  choose p hd hp hz using hs
  let V := restrictTotalDegree (Var u) ℂ D
  let v : F → V := fun i => ⟨p i, (mem_restrictTotalDegree _ _ _).mpr (hd i)⟩
  have hi : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h₀ := congrArg V.subtype hg
    rw [map_sum, map_zero] at h₀
    simp only [map_smul] at h₀
    have he := congrArg (eval (point Y Z i.val)) h₀
    rw [map_sum, map_zero, Finset.sum_eq_single i] at he
    · rw [smul_eval] at he
      exact (mul_eq_zero.mp he).resolve_right (hp i)
    · intro j _ hji
      rw [smul_eval]
      change g j * eval (point Y Z i.val) (p j) = 0
      rw [hz j i.val i.property (fun hij => hji (Subtype.ext hij.symm)), mul_zero]
    · simp
  simpa only [Fintype.card_coe] using
    hi.fintype_card_le_finrank.trans (finrank_bound u D)

end Unity.DividedRows
end
