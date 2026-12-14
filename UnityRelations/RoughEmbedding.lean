module

public import UnityRelations.CyclotomicGram
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace Unity.RoughEmbedding

open Finset Real CyclotomicBox CyclotomicGram CyclotomicConjugates
open scoped BigOperators Classical ComplexConjugate InnerProductSpace
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] (n : P → ℕ)

abbrev J := BasisDigits n × Bool
abbrev V := EuclideanSpace ℝ (J n)

def normal : ℝ := sqrt (Fintype.card (BasisDigits n))

theorem card_pos (hn : ∀ p, 0 < n p) : 0 < Fintype.card (BasisDigits n) := by
  rw [Fintype.card_pi]
  simpa only [Fintype.card_fin] using Finset.prod_pos (fun p _ => hn p)

theorem normal_pos (hn : ∀ p, 0 < n p) : 0 < normal n :=
  sqrt_pos.mpr (by exact_mod_cast card_pos n hn)

def feature (z : BasisDigits n → ℂ) (i : J n) : ℝ := if i.2 then (z i.1).im else (z i.1).re

def encode : (J n → ℝ) →ₗ[ℝ] V n :=
  (normal n)⁻¹ • (WithLp.linearEquiv 2 ℝ (J n → ℝ)).symm.toLinearMap

def feat : (BasisDigits n → ℂ) →ₗ[ℝ] (J n → ℝ) :=
  { toFun := feature n
    map_add' := by intro z w; funext i; rcases i with ⟨i,j⟩; cases j <;> simp [feature]
    map_smul' := by
      intro s z
      funext i
      rcases i with ⟨i,j⟩
      cases j <;> simp [feature,Complex.real_smul,Complex.mul_re,Complex.mul_im] }

def cv : (BasisDigits n → ℂ) →ₗ[ℝ] V n := (encode n).comp (feat n)

def atom (t : Digits n) : V n := cv n (fun b => valueAt n b t)

theorem encode_apply (u : J n → ℝ) (i : J n) :
    encode n u i = (normal n)⁻¹ * u i := rfl

theorem cv_apply (z : BasisDigits n → ℂ) (i : J n) :
    cv n z i = (normal n)⁻¹ * feature n z i := rfl

omit [Fintype P] [DecidableEq P] in
theorem feature_abs (z : BasisDigits n → ℂ) (i : J n) :
    |feature n z i| ≤ ‖z i.1‖ := by
  cases h : i.2 <;> simp [feature,h,Complex.abs_re_le_norm,Complex.abs_im_le_norm]

theorem encode_small (hn : ∀ p, 0 < n p) {ε : ℝ} (hε : 0 ≤ ε)
    (u : J n → ℝ) (hu : ∀ i, |u i| ≤ ε/2) : ‖encode n u‖ ≤ ε := by
  apply (sq_le_sq₀ (norm_nonneg _) hε).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hn' := normal_pos n hn
  calc
    _ ≤ ∑ i : J n, ((normal n)⁻¹ * (ε/2))^2 := by
      apply sum_le_sum
      intro i _
      rw [encode_apply]
      have H := mul_le_mul_of_nonneg_left (hu i) (inv_nonneg.mpr hn'.le)
      nlinarith only [sq_abs (u i), mul_pow (normal n)⁻¹ (u i) 2,
        mul_pow (normal n)⁻¹ (ε/2) 2,
        (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ (normal n)⁻¹ * (ε/2))).mpr H]
    _ ≤ ε^2 := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,mul_pow,inv_pow]
      rw [show normal n ^ 2 = Fintype.card (BasisDigits n) from sq_sqrt (by positivity)]
      have hN : (0:ℝ) < Fintype.card (BasisDigits n) := by exact_mod_cast card_pos n hn
      field_simp
      nlinarith

theorem inner_cv (hn : ∀ p, 0 < n p) (z w : BasisDigits n → ℂ) :
    ⟪cv n z,cv n w⟫_ℝ =
    (∑ b, (z b * conj (w b)).re) / Fintype.card (BasisDigits n) := by
  have hN := normal_pos n hn
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    cv_apply,Fintype.sum_prod_type, Fintype.sum_bool]
  have hi (b : BasisDigits n) : ((normal n)⁻¹ * feature n w (b,false)) *
      ((normal n)⁻¹ * feature n z (b,false)) +
      ((normal n)⁻¹ * feature n w (b,true)) * ((normal n)⁻¹ * feature n z (b,true)) =
      (normal n)⁻¹ ^ 2 * (z b * conj (w b)).re := by
    simp [feature,Complex.mul_re]
    ring
  rw [sum_congr rfl (fun b _ => by simpa only [add_comm] using hi b),← mul_sum,inv_pow,normal,sq_sqrt (by positivity)]
  ring

theorem inner_atom (hn : ∀ p, 0 < n p) (x y : Digits n) :
    ⟪atom n x,atom n y⟫_ℝ = gram n x y := by
  unfold atom
  rw [inner_cv n hn]
  have h := congrArg Complex.re (conjugate_sum n hn x y)
  rw [Complex.re_sum] at h
  conv at h => rhs; simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [h,mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast (card_pos n hn).ne')]

theorem atom_norm (hn : ∀ p, 0 < n p) (x : Digits n) : ‖atom n x‖ = 1 := by
  have h := inner_atom n hn x x
  rw [real_inner_self_eq_norm_sq,gram_self] at h
  nlinarith [norm_nonneg (atom n x)]

def vector (c : Digits n → ℤ) : V n := ∑ t, (c t:ℝ) • atom n t

theorem vector_eq (c : Digits n → ℤ) :
    vector n c = cv n (fun b => totalAt n b c) := by
  unfold vector
  have hh : (fun b => totalAt n b c) =
      ∑ t, (c t:ℝ) • (fun b => valueAt n b t) := by
    funext b
    simp [totalAt,Complex.real_smul]
  rw [hh,map_sum]
  simp only [map_smul,atom]

theorem vector_inner (hn : ∀ p, 0 < n p) (c d : Digits n → ℤ) :
    ⟪vector n c,vector n d⟫_ℝ = ∑ x, ∑ y, (c x:ℝ)*(d y:ℝ)*gram n x y := by
  simp only [vector,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,inner_atom n hn]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    exact sum_congr rfl fun y _ => by ring

theorem vector_lower (hp : ∀ p, (n p+1).Prime)
    (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1)) {c : Digits n → ℤ}
    (hc : PrimeCycle.total n c ≠ 0) : 1 ≤ ‖vector n c‖ := by
  have hn (p : P) : 0 < n p := by have := (hp p).two_le; omega
  have h := mean_sq_ge_one n hp hco c hc
  rw [vector_eq]
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,inner_cv n hn]
  simp_rw [Complex.mul_conj,Complex.ofReal_re,← Complex.sq_norm]
  simpa only [one_pow,div_eq_mul_inv,mul_comm] using h

end
end Unity.RoughEmbedding
