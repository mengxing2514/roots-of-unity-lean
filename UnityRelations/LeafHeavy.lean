module

public import UnityRelations.LeafHeavyEnergy
public import UnityRelations.LeafHeavyRecord
public import UnityRelations.LeafGeometryDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a fixed record to the count of sums of row vectors

The large-root contributions translate the family by one known vector.
The remaining vectors have integer coordinates of controlled energy, so
the estimate for the low lattice applies. The records may differ between
the q summands, provided they are fixed throughout the family.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafHeavy
open Unity.MiddleScan Finset Real
open scoped Classical

variable {ι : Type} [Fintype ι] {n d H P q m : ℕ} {C : ℝ}

omit [Fintype ι] in
theorem qsum_decompose (P : ℕ) (L : Fin q → ι → Row) :
    qsum L = qsum (fun j => heavy P (L j)) + qsum (fun j => light P (L j)) := by
  funext i
  simp only [qsum, Pi.add_apply, Finset.sum_apply, sums, ← Finset.sum_add_distrib,
    split_value]

theorem qsum_translate {L K : Fin q → ι → Row} (he : ∀ j, R P (L j) = R P (K j)) :
    qsum L - qsum (fun j => heavy P (K j)) = qsum (fun j => light P (L j)) := by
  have hm : qsum (fun j => heavy P (L j)) = qsum (fun j => heavy P (K j)) :=
    Finset.sum_congr rfl fun j _ => recover_sums (he j)
  rw [qsum_decompose P L, hm, add_sub_cancel_left]

/-- The row count after subtraction of the large multiplicities. -/
theorem light_bound (h : LeafGeometry.Bound C P)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, P ^ 20 < p) (hdp : ∀ p ∈ d.primeFactors, p ≤ P)
    (hH : H ≤ P) (hq : q ≤ P)
    (g : ι → ℂ) (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (A : Finset (ι → ℂ)) (z : ℂ) (hz : ∀ v ∈ A, ∑ i, g i * v i = z)
    (hA : ∀ v ∈ A, ∃ L : Fin q → ι → Row,
      (∀ j, Valid d H m (L j)) ∧ qsum (fun j => light P (L j)) = v) :
    (A.card : ℝ) ≤ Real.exp (C * ((m : ℝ) + Fintype.card ι)) := by
  have hd' : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hf : {x : ℂ | x ^ d = 1}.Finite :=
    (HeightEdges.roots d).finite_toSet.subset fun x hx => (HeightEdges.mem_roots hd').mpr hx
  let _ : Fintype (Low d) := hf.fintype
  refine h hn hd hc hnp hdp g hi hg A z hz ?_
  intro v hv
  obtain ⟨L, hL, rfl⟩ := hA v hv
  exact qsum_energy L hL hH hq

/-- A common high weighted sum and fixed records suffice for the original rows. -/
theorem qsum_bound (h : LeafGeometry.Bound C P) (hC : 0 ≤ C)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, P ^ 20 < p) (hdp : ∀ p ∈ d.primeFactors, p ≤ P)
    (hH : H ≤ P) (hq : q ≤ P) (hι : Fintype.card ι ≤ m)
    (g : ι → ℂ) (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (S : Fin q → Finset (Entry ι)) (A : Finset (ι → ℂ)) (z : ℂ)
    (hz : ∀ v ∈ A, ∑ i, g i * v i = z)
    (hA : ∀ v ∈ A, ∃ L : Fin q → ι → Row,
      (∀ j, Valid d H m (L j) ∧ R P (L j) = S j) ∧ qsum L = v) :
    (A.card : ℝ) ≤ Real.exp ((2 * C) * m) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · rw [card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  obtain ⟨K, hK, _⟩ := hA v₀ hv₀
  let w := qsum (fun j => heavy P (K j))
  let T := A.image (fun v => v - w)
  have he : T.card = A.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have ht : ∀ v ∈ T, ∑ i, g i * v i = z - ∑ i, g i * w i := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hz u hu]
  rw [← he]
  refine le_trans (light_bound (m := m) h hn hd hc hnp hdp hH hq g hi hg T _ ht ?_) ?_
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨L, hL, rfl⟩ := hA u hu
    exact ⟨L, fun j => (hL j).1,
      (qsum_translate (fun j => (hL j).2.trans (hK j).2.symm)).symm⟩
  · apply Real.exp_le_exp.mpr
    have hm : (Fintype.card ι : ℝ) ≤ m := by exact_mod_cast hι
    linarith only [mul_le_mul_of_nonneg_left hm hC]

end Unity.LeafHeavy
end
