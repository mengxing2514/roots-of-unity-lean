module

public import UnityRelations.IsotropicMinor
public import UnityRelations.SampledRankTotal
public import UnityRelations.ConjugateRowsPrepare
public import UnityRelations.DividedRows

/-!
# Certificates for independent rows

A point of the family is allowed its own rational basis, column
transformation and weights. The two power coordinates and the budget are
common. A small sum of rank deficits supplies the monomials at that point.
-/

@[expose] public section
noncomputable section

namespace Unity.RowSampling
open Finset Module Unity.ProgressionVariance Unity.ConjugateRows Unity.SampledBasis
open scoped Classical

variable {m u : ℕ} [NeZero m] {α : Type*} [Fintype α]

/-- An ordered row, with a separate witness at each point. -/
def Admissible (m : ℕ) (W : Submodule ℚ ℂ) (z : Fin u → ℂ) : Prop :=
  (∀ i, z i ^ m = 1) ∧ LinearIndependent ℚ z ∧
  ∃ b : Fin u → ℚ, (∀ i, b i ≠ 0) ∧ (∑ i, (b i : ℂ) * z i) ∈ W

def Certified (z : α → Fin u → ℂ) (D : ℕ) (x : α) (B C : ZMod m) : Prop :=
  ∃ (r : ℕ) (j k : DividedRows.A r u → ℕ) (X : Matrix (DividedRows.A r u) (Fin r) ℂ),
    DividedRows.Local univ (fun y i => z y i ^ B.val)
      (fun y i => z y i ^ C.val) D x j k X

theorem certified_card (z : α → Fin u → ℂ) (hz : ∀ x i, z x i ^ m = 1)
    (hi : Function.Injective z) (D : ℕ) (B C : ZMod m) (hg : Good B C)
    (s : Finset α) (hs : ∀ x ∈ s, Certified z D x B C) :
    s.card ≤ (D + 2*u).choose (2*u) := by
  apply DividedRows.card_le (Y := fun y i => z y i ^ B.val) (Z := fun y i => z y i ^ C.val)
  · intro x _ y _ h
    exact hi (funext fun i => recover hg (hz x i) (hz y i)
      (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i))
  · intro x hx
    obtain ⟨r, j, k, X, hl⟩ := hs x hx
    exact ⟨r, j, k, X, hl.degree, hl.base, fun y _ => hl.relation y (mem_univ _), hl.regular⟩

theorem selection_cost {r : ℕ} (s : Finset Grid) (f : DividedRows.A r u ↪ Grid)
    (hf : ∀ a, f a ∈ s) :
    (∑ a, ((f a).1 + (f a).2)) ≤ ∑ p ∈ s, size p := by
  apply sum_le_sum_of_injOn (⇑f) f.injective.injOn
  · exact image_subset_iff.mpr fun a _ => hf a
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => Nat.zero_le _

theorem at_point (W : Submodule ℚ ℂ) [Module.Finite ℚ W]
    (z : α → Fin u → ℂ) (hz : ∀ x, Admissible m W (z x)) (hu : 0 < u)
    (T K : ℕ) (hT : 0 < T)
    (hscale : (m : ℝ) / m.totient * (finrank ℚ W + u : ℕ) ≤ (T : ℝ)^2) (x : α) :
    ∃ d : ZMod m → ZMod m → ZMod m → ℕ,
      (∑ B, ∑ C, ∑ A, if Good B C then (d A B C : ℝ) else 0) ≤
        2000 * (m : ℝ)^3 * (finrank ℚ W + u : ℕ) * T ∧
      ∀ A B C, d A B C < K → Certified z (20*K) x B C := by
  obtain ⟨r, hur, hr, v, e, hi, he, hw⟩ := prepare W (z x) (hz x).1 (hz x).2.1
  obtain ⟨c, U, _, _, hbal⟩ := IsotropicRows.padded_balance v hi (hu.trans_le hur)
  let V := IsotropicRows.pad (Matrix.of fun n i => c n * (matrix v * U) n i)
  refine ⟨fun A B C => total (IsotropicMinor.raw V A B C) K,
    SampledRank.total_le V T K _ _ hT ?_ hscale hbal.1 hbal.2, ?_⟩
  · rw [Fintype.card_fin]
    exact_mod_cast hr.trans_eq (Nat.add_comm _ _)
  intro A B C hsmall
  obtain ⟨s, hs, hli, hd⟩ := basis_of_total (IsotropicMinor.raw V A B C) hsmall
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
  obtain ⟨f, hf, hunit, hdet⟩ := IsotropicMinor.select v e (z x) he (hz x).1 c U A B C s hs hli
  let j := fun a => (f a).1
  let k := fun a => (f a).2
  refine ⟨r, j, k, sample v A B C j k hunit,
    (selection_cost s f hf).trans (hd.trans (Nat.mul_le_mul_left 20 hsmall.le)),
    local_base A B C j k hunit e he (hz x).1, ?_, hdet⟩
  intro y _
  obtain ⟨b, hb, hm⟩ := (hz y).2.2
  exact local_relation A B C j k hunit hw (hz y).1 b hb hm

end Unity.RowSampling
