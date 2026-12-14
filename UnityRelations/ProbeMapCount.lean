module

public import UnityRelations.ProbeMapDefs
public import UnityRelations.WeightedFieldConductor
import Mathlib.Tactic.Ring

/-! Independent choices at a prime and at all remaining axes. -/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Finset Unity.WeightedField
open scoped Classical

/-- A sparse vector evaluation on the low roots. Each individual root
contributes at most one signed coordinate, and at least the totient
fraction of trials detect every nonzero sum. -/
structure Sparse (d : ℕ) {Ω I : Type} [Fintype Ω] [Fintype I]
    (T : Ω → ℂ → I → ℤ) : Prop where
  size : ∀ ω z, z ^ d = 1 → ∑ j, (T ω z j).natAbs ≤ 1
  test : ∀ {E : IntermediateField ℚ ℂ}, Fresh E d →
    ∀ {ι : Type} [Fintype ι] (a y : ι → ℂ), (∀ i, a i ∈ E) → (∀ i, y i ^ d = 1) →
      ((∑ i, a i * y i) = 0 → ∀ ω j, (∑ i, a i * (T ω (y i) j : ℂ)) = 0) ∧
      ((∑ i, a i * y i) ≠ 0 →
        d.totient * Fintype.card Ω ≤ d * (univ.filter (fun ω =>
          ∃ j, (∑ i, a i * (T ω (y i) j : ℂ)) ≠ 0)).card)

theorem count_branches {d p : ℕ} {Ω : Type} [Fintype Ω] (hp : p.Prime)
    (hc : d.Coprime p) (G : Finset (Fin p)) (hg : p - 1 ≤ G.card)
    (H : Fin p × Ω → Prop) [DecidablePred H]
    (hh : ∀ t ∈ G, d.totient * Fintype.card Ω ≤
      d * (univ.filter (fun ω => H (t, ω))).card) :
    (d * p).totient * Fintype.card (Fin p × Ω) ≤ d * p * (univ.filter H).card := by
  let b := fun t : Fin p => (univ.filter (fun ω => H (t, ω))).card
  have he : (univ.filter H).card = ∑ t, b t := by
    simp only [b, Finset.card_filter, Fintype.sum_prod_type]
  have hsum : (p - 1) * (d.totient * Fintype.card Ω) ≤ d * (univ.filter H).card := by
    calc
      _ ≤ G.card * (d.totient * Fintype.card Ω) := Nat.mul_le_mul_right _ hg
      _ = ∑ _ ∈ G, d.totient * Fintype.card Ω := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ G, d * b t := Finset.sum_le_sum hh
      _ ≤ ∑ t, d * b t := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = _ := by rw [← Finset.mul_sum, he]
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Fintype.card_prod, Fintype.card_fin]
  convert Nat.mul_le_mul_left p hsum using 1 <;> ring

end Unity.ProbeMap
end
