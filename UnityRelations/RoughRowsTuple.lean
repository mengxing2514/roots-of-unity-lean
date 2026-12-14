module

public import UnityRelations.RoughRowsDefs
public import UnityRelations.RowSpaceWitness
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Remove the normalized final term of a homogeneous relation.
The remaining coefficients are rescaled by its negative reciprocal. -/
noncomputable section
namespace Unity.RoughRows
open Unity.RowSpace Finset
open scoped Classical

variable {n d k : ℕ}

theorem Valid.of_tuple {ι : Type*} [Fintype ι] (z : ι → ℂ) (c : ι → ℚ)
    (hr : ∀ i, z i ^ (n*d) = 1) (hs : (∑ i, (c i : ℂ) * z i) = 1)
    (hf : ∀ J : Finset ι, J.Nonempty → (∑ i ∈ J, (c i : ℂ) * z i) ≠ 0) :
    Valid n d (univ.val.map z) := by
  let g (i : ι) := (z i,c i)
  have ht (J : Finset ι) : total (J.val.map g) = ∑ i ∈ J, (c i : ℂ) * z i := by
    simpa only [g,Rat.smul_def] using total_map J z c
  refine ⟨?_,univ.val.map g,?_,(ht univ).trans hs,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact hr i
  · rw [Multiset.map_map]; rfl
  · intro L hL hne
    obtain ⟨U,V,hUV,rfl⟩ := split_map g hL
    have hu : U ≤ (univ : Finset ι).val := hUV.symm ▸ le_self_add
    let J : Finset ι := ⟨U,Multiset.nodup_of_le hu univ.nodup⟩
    have hJ : J.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      exact hne (Multiset.map_eq_zero.mpr (show U = 0 from val_eq_zero.mpr he))
    exact fun hz => hf J hJ ((ht J).symm.trans hz)

theorem Valid.of_normalized {z : Fin (k+1) → ℂ} {c : Fin (k+1) → ℚ}
    (hz : Variable.Normalized z) (hr : ∀ i, z i ^ (n*d) = 1) (hc : ∀ i, c i ≠ 0)
    (hmin : Variable.Minimal (fun i => (c i : ℂ) * z i)) :
    Valid n d (univ.val.map (fun i : Fin k => z i.castSucc)) := by
  let a := -(c (Fin.last k))⁻¹
  have ha : (a : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (hc _)))
  have he (J : Finset (Fin k)) :
      (∑ i ∈ J, ((a * c i.castSucc : ℚ) : ℂ) * z i.castSucc) =
        (a : ℂ) * ∑ i ∈ J, (c i.castSucc : ℂ) * z i.castSucc := by
    simp only [Rat.cast_mul,mul_assoc,mul_sum]
  refine Valid.of_tuple _ (fun i => a * c i.castSucc) (fun i => hr _) ?_ ?_
  · have hs := hmin.1
    rw [Fin.sum_univ_castSucc,hz (Fin.last k) rfl,mul_one] at hs
    rw [he,eq_neg_of_add_eq_zero_left hs]
    unfold a
    rw [Rat.cast_neg,Rat.cast_inv,neg_mul_neg,inv_mul_cancel₀ (Rat.cast_ne_zero.mpr (hc _))]
  · intro J hJ
    have hproper : J.map Fin.castSuccEmb ≠ univ := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_map.mp (show Fin.last k ∈ J.map Fin.castSuccEmb by rw [h]; simp)
      exact Fin.castSucc_ne_last i hi
    have hh := hmin.2 (J.map Fin.castSuccEmb) (map_nonempty.mpr hJ) hproper
    rw [sum_map] at hh
    rw [he]
    exact mul_ne_zero ha hh

theorem Valid.of_rational {P : Set ℕ} {z : Fin (k+1) → ℂ}
    (hz : z ∈ Variable.Rational P (k+1)) (hr : ∀ i, z i ^ (n*d) = 1) :
    Valid n d (univ.val.map (fun i : Fin k => z i.castSucc)) := by
  obtain ⟨ho,_,c,hc,hmin⟩ := hz
  exact Valid.of_normalized ho hr hc hmin

end Unity.RoughRows
end
