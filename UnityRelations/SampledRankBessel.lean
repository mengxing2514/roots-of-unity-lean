module

public import UnityRelations.SampledRankGram
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Sum an estimate for each null vector over an orthonormal basis
of the kernel. For each component, Bessel's inequality charges the
corresponding error matrix at most its squared Frobenius norm. -/
noncomputable section
namespace Unity.SampledRank
open Finset Module
open scoped ComplexInnerProductSpace

variable {ι σ μ : Type*}

def block (x : Fin 3 × ι → ℂ) (l : Fin 3) (i : ι) : ℂ := x (l,i)

variable [Fintype ι]

theorem sqNorm_blocks (x : Fin 3 × ι → ℂ) :
    sqNorm x = sqNorm (block x 0) + sqNorm (block x 1) + sqNorm (block x 2) := by
  rw [sqNorm,Fintype.sum_prod_type,Fin.sum_univ_three]
  rfl

def penalty (D : ι → ι → ℂ) (x : Fin 3 × ι → ℂ) : ℝ :=
  24 * sqNorm (act D (block x 0)) + 4 * sqNorm (act D (block x 1)) +
    4 * sqNorm (act D (block x 2))

private def probe (l : Fin 3) (u : ι → ℂ) : EuclideanSpace ℂ (Fin 3 × ι) :=
  WithLp.toLp 2 (fun p : Fin 3 × ι => if p.1 = l then star (u p.2) else 0)

private theorem probe_inner (l : Fin 3) (u : ι → ℂ) (x : EuclideanSpace ℂ (Fin 3 × ι)) :
    inner ℂ (probe l u) x = evaluate u (block x.ofLp l) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,sum_eq_single l]
  · simp only [probe,RCLike.inner_apply',starRingEnd_apply,WithLp.ofLp_toLp,
      ite_true,star_star,evaluate,block]
  · intro j _ hj
    simp [probe,hj]
  · simp

private theorem probe_norm (l : Fin 3) (u : ι → ℂ) :
    ‖probe l u‖^2 = sqNorm u := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_eq_single l]
  · simp [probe,sqNorm]
  · intro j _ hj
    simp [probe,hj]
  · simp

variable [Fintype σ] {e : σ → EuclideanSpace ℂ (Fin 3 × ι)}

theorem bessel_block (he : Orthonormal ℂ e) (D : ι → ι → ℂ) (l : Fin 3) :
    ∑ i, sqNorm (act D (block (e i).ofLp l)) ≤ frob D := by
  unfold sqNorm
  rw [sum_comm]
  unfold frob
  apply sum_le_sum
  intro j _
  have h := he.sum_inner_products_le (probe l (D j)) (s := univ)
  rw [probe_norm] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro i _
  rw [norm_inner_symm,probe_inner]
  rfl

theorem bessel_penalty (he : Orthonormal ℂ e) (D : ι → ι → ℂ) :
    ∑ i, penalty D (e i).ofLp ≤ 32 * frob D := by
  simp only [penalty,sum_add_distrib,← mul_sum]
  linarith only [bessel_block he D 0,bessel_block he D 1,bessel_block he D 2]

variable [Fintype μ] [DecidableEq ι]

theorem rank_from_kernel (M : Matrix μ (Fin 3 × ι) ℂ) (D E F : ι → ι → ℂ)
    (h : ∀ x : Fin 3 × ι → ℂ, M.mulVec x = 0 →
      sqNorm x ≤ penalty D x + penalty E x + penalty F x) :
    ((3 * Fintype.card ι - M.rank : ℕ) : ℝ) ≤ 32 * (frob D + frob E + frob F) := by
  let L := M.toEuclideanLin
  let K := LinearMap.ker L
  let b := stdOrthonormalBasis ℂ K
  let e : Fin (finrank ℂ K) → EuclideanSpace ℂ (Fin 3 × ι) := K.subtypeₗᵢ ∘ b
  have he : Orthonormal ℂ e := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hker (i) : M.mulVec (e i).ofLp = 0 := by
    have hh : L (e i) = 0 := (b i).property
    change Matrix.toLpLin 2 2 M (e i) = 0 at hh
    rw [Matrix.toLpLin_apply] at hh
    exact congrArg WithLp.ofLp hh
  have hu (i) : sqNorm (e i).ofLp = 1 := by
    change ∑ j, ‖(e i).ofLp j‖^2 = (1 : ℝ)
    rw [← EuclideanSpace.norm_sq_eq,he.1 i,one_pow]
  have hd : M.rank + finrank ℂ K = 3 * Fintype.card ι := by
    have hr : M.rank = finrank ℂ (LinearMap.range L) :=
      M.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun μ ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 3 × ι) ℂ).toBasis
    rw [hr]
    simpa only [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,K] using
      L.finrank_range_add_finrank_ker
  rw [show 3 * Fintype.card ι - M.rank = finrank ℂ K by omega]
  have hs := sum_le_sum (s := (univ : Finset (Fin (finrank ℂ K))))
    (fun i _ => h (e i).ofLp (hker i))
  simp only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sum_add_distrib] at hs
  rw [mul_add,mul_add]
  exact hs.trans (add_le_add (add_le_add (bessel_penalty he D) (bessel_penalty he E))
    (bessel_penalty he F))

end Unity.SampledRank
end
