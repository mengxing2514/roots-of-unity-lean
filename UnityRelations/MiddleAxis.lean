module

public import UnityRelations.MiddleAxisKernel
public import UnityRelations.MiddleScanPair

@[expose] public section

noncomputable section
namespace Unity.MiddleAxis

open Finset Unity.RoughConnected Unity.MiddleScan
open scoped Classical

open Unity.FieldAxes

variable {k m p d : ℕ} {u : Fin p → ℂ}

/-- The same arbitrary order of the digits meets the reference scan's
zero sum hypothesis. -/
theorem sum_digits (hp : p.Prime) (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) :
    ∑ i, u i = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let w := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  obtain ⟨e,he⟩ := enumerate hw hu hi
  calc
    _ = ∑ i : Fin p, w ^ (e i).val := sum_congr rfl fun i _ => he i
    _ = ∑ i : Fin p, w ^ i.val := Equiv.sum_comp e (fun i => w ^ i.val)
    _ = 0 := (Fin.sum_univ_eq_sum_range (fun i => w ^ i) _).trans (hw.geom_sum_eq_zero hp.one_lt)

theorem value_mem {n : ℕ} {L : Row} (hL : ∀ x ∈ L, x.1 ^ n = 1) : value L ∈ F n := by
  induction L using Multiset.induction_on with
  | empty => rw [value_zero]; exact (F n).zero_mem
  | cons x L ih =>
    rw [value, Multiset.map_cons, Multiset.sum_cons]
    exact (F n).add_mem ((F n).mul_mem ((F n).intCast_mem _)
      (mem_F (hL x (Multiset.mem_cons_self ..))))
      (ih (fun y hy => hL y (Multiset.mem_cons_of_mem hy)))

private theorem map_labels (A : ℂ →ₗ[ℚ] ℂ) (a : ℤ) (b : ℂ) :
    A ((a : ℂ) * b) = (a : ℂ) * A b := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

/-- The maps are chosen before the old labels, their coefficients, the high
roots, the rows, or the target, so one family suffices for an entire sample. -/
theorem exists_maps [NeZero p] (hp : p.Prime) (hk : 0 < k) (hm : 0 < m) (hd : 0 < d)
    (hc : p.Coprime (k*(m*d))) (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) :
    ∃ A : Fin p → (ℂ →ₗ[ℚ] ℂ), A 0 = 0 ∧
      ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (a : ι → ℤ) (b : ι → ℂ) (h : τ → ℂ)
        (L : τ → Row) (β : ℂ), (∀ t, h t ^ k = 1) →
        (∀ t, ∀ x ∈ L t, x.1 ^ (p*m*d) = 1) →
        (∑ i, (a i : ℂ) * b i) + (∑ t, h t * value (L t)) = β →
        ∀ j, (∑ i, (a i : ℂ) * A j (b i)) +
        (∑ t, h t * (value (rows m d u (L t) j) - value (rows m d u (L t) 0))) = A j β := by
  obtain ⟨A,h0,hA⟩ := difference_maps hp (Nat.mul_pos hk (Nat.mul_pos hm hd)) hc hu hi
  refine ⟨A,h0,?_⟩
  intro ι τ _ _ a b h L β hh hL he j
  have hcp := (Nat.coprime_mul_iff_right.mp hc).2
  have hrow (t : τ) : A j (h t * value (L t)) =
      h t * (value (rows m d u (L t) j) - value (rows m d u (L t) 0)) := by
    let X := rows m d u (L t)
    have hmem (i : Fin p) : h t * value (X i) ∈ F (k*(m*d)) :=
      (F _).mul_mem (F_mono (Nat.dvd_mul_right k (m*d)) (mem_F (hh t)))
        (F_mono (Nat.dvd_mul_left (m*d) k) (value_mem (rows_pow hcp (hL t) u i)))
    have hv : h t * value (L t) = ∑ i, u i * (h t * value (X i)) := by
      rw [← show value (restore u X) = value (L t) from
        congrArg value (restore_rows hp hcp hu hi (hL t)), value_restore, Finset.mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [hv, hA (fun i => h t * value (X i)) hmem, mul_sub]
  rw [← he, map_add, map_sum, map_sum]
  simp only [map_labels, hrow]

end Unity.MiddleAxis
end
