module

public import UnityRelations.LeafHeavySplit
import Mathlib.Tactic.Ring

/-! Reading multiplicities, coefficients and row sums from the record. -/

@[expose] public section
noncomputable section
namespace Unity.LeafHeavy
open Unity.MiddleScan Finset
open scoped Classical

variable {ι : Type*} {P d : ℕ}

private theorem coeff_cons (z : Letter) (M : Row) (x : ℂ) :
    coeff (z ::ₘ M) x = (if x = z.1 then z.2 else 0) + coeff M x := by
  by_cases h : x = z.1 <;> simp [coeff, fibre, h]

theorem expansion (M : Row) (S : Finset ℂ) (hS : ∀ z ∈ M, z.1 ∈ S) :
    value M = ∑ x ∈ S, (coeff M x : ℂ) * x := by
  induction M using Multiset.induction_on with
  | empty => simp [value, coeff, fibre]
  | @cons z M ih =>
    have h := ih (fun v hv => hS v (Multiset.mem_cons_of_mem hv))
    have hz := hS z (Multiset.mem_cons_self z M)
    have he : value (z ::ₘ M) = (z.2 : ℂ) * z.1 + value M := by simp [value]
    rw [he, h]
    simp only [coeff_cons, Int.cast_add, Int.cast_ite, Int.cast_zero, add_mul, ite_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hz]

variable [Fintype ι] {L K : ι → Row}

private theorem recover_positive (he : R P L = R P K) (i : ι) (x : ℂ)
    (h : 0 < mult (heavy P L i) x) :
    mult (heavy P K i) x = mult (heavy P L i) x ∧
      coeff (heavy P K i) x = coeff (heavy P L i) x := by
  have hv := mem_record.mpr ⟨h, rfl, rfl⟩
  rw [he] at hv
  exact (mem_record.mp hv).2

theorem recover_mult (he : R P L = R P K) (i : ι) (x : ℂ) :
    mult (heavy P L i) x = mult (heavy P K i) x := by
  by_cases h : 0 < mult (heavy P L i) x
  · exact (recover_positive he i x h).1.symm
  by_cases h' : 0 < mult (heavy P K i) x
  · exact (recover_positive he.symm i x h').1
  omega

theorem recover_coeff (he : R P L = R P K) (i : ι) (x : ℂ) :
    coeff (heavy P L i) x = coeff (heavy P K i) x := by
  by_cases h : 0 < mult (heavy P L i) x
  · exact (recover_positive he i x h).2.symm
  have hz := Nat.eq_zero_of_not_pos h
  rw [coeff_zero hz, coeff_zero ((recover_mult he i x).symm.trans hz)]

theorem recover_roots (he : R P L = R P K) (i : ι) :
    (heavy P L i).map Prod.fst = (heavy P K i).map Prod.fst :=
  Multiset.ext.mpr (recover_mult he i)

theorem recover_value (he : R P L = R P K) (i : ι) :
    value (heavy P L i) = value (heavy P K i) := by
  let S := ((heavy P L i).map Prod.fst).toFinset
  have h₁ : ∀ z ∈ heavy P L i, z.1 ∈ S :=
    fun z hz => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
  have h₂ : ∀ z ∈ heavy P K i, z.1 ∈ S := by
    intro z hz
    apply Multiset.mem_toFinset.mpr
    rw [recover_roots he i]
    exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  rw [expansion _ S h₁, expansion _ S h₂]
  exact Finset.sum_congr rfl fun x _ => by rw [recover_coeff he i x]

theorem recover_sums (he : R P L = R P K) : sums (heavy P L) = sums (heavy P K) :=
  funext (recover_value he)

end Unity.LeafHeavy
end
