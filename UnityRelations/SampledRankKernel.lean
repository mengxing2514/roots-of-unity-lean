module

public import UnityRelations.SampledRankBessel

@[expose] public section

/-!
# The three square windows

Scale the first column block by 8T. In each window one of the three
coefficients is at least 8T, while one or both of the others are at
most T. The resulting three inequalities hold pointwise on the kernel.
-/
noncomputable section
namespace Unity.SampledRank
open Unity.ProgressionVariance Finset

variable {m T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaled (v : ZMod m → ι → ℂ) (T : ℕ) (A B C : ZMod m) :
    Matrix (Index T) (Fin 3 × ι) ℂ :=
  sample v T A B C * Matrix.diagonal
    (fun p : Fin 3 × ι => if p.1 = 0 then ((8*T : ℕ) : ℂ) else 1)

theorem kernel_row {v : ZMod m → ι → ℂ} {A B C : ZMod m}
    {x : Fin 3 × ι → ℂ} (hx : (scaled v T A B C).mulVec x = 0)
    {j k : ℕ} (hj : j < 10*T) (hk : k < 10*T) :
    let u := v (point A B C j k)
    ((8*T : ℕ) : ℂ) * evaluate u (block x 0) + (j : ℂ) * evaluate u (block x 1) +
      (k : ℂ) * evaluate u (block x 2) = 0 := by
  let jk : Index T := (⟨j,hj⟩,⟨k,hk⟩)
  have he := congrFun hx jk
  change ∑ p, scaled v T A B C jk p * x p = 0 at he
  rw [Fintype.sum_prod_type,Fin.sum_univ_three] at he
  refine Eq.trans ?_ he
  dsimp only [evaluate,block]
  simp only [mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_))
    (sum_congr rfl ?_)
  all_goals
    intro i _
    norm_num [scaled,Matrix.mul_diagonal,sample,jk]
    ring

theorem row_axis {p q r a b : ℕ} {u v z : ℂ} (hT : 0 < T) (hp : 8*T ≤ p)
    (hq : q ≤ a*T) (hr : r ≤ b*T)
    (h : (p : ℂ)*u + (q : ℂ)*v + (r : ℂ)*z = 0) :
    32 * ‖u‖^2 ≤ (a : ℝ)^2 * ‖v‖^2 + (b : ℝ)^2 * ‖z‖^2 := by
  rw [add_assoc] at h
  have he : ‖(p : ℂ)*u‖ ≤ ‖(q : ℂ)*v‖ + ‖(r : ℂ)*z‖ := by
    rw [eq_neg_of_add_eq_zero_left h,norm_neg]
    exact norm_add_le _ _
  simp only [norm_mul,Complex.norm_natCast] at he
  have hp' : 8 * (T : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (q : ℝ) ≤ (a : ℝ) * T := by exact_mod_cast hq
  have hr' : (r : ℝ) ≤ (b : ℝ) * T := by exact_mod_cast hr
  have hv : 8 * ‖u‖ ≤ (a : ℝ) * ‖v‖ + (b : ℝ) * ‖z‖ := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (T : ℝ))
    linarith only [he,mul_le_mul_of_nonneg_right hp' (norm_nonneg u),
      mul_le_mul_of_nonneg_right hq' (norm_nonneg v),mul_le_mul_of_nonneg_right hr' (norm_nonneg z)]
  linarith only [pow_le_pow_left₀ (by positivity) hv 2,
    sq_nonneg ((a : ℝ)*‖v‖ - (b : ℝ)*‖z‖)]

def square (v : ZMod m → ι → ℂ) (T j₀ k₀ : ℕ) (A B C : ZMod m) :
    Fin T × Fin T → ι → ℂ :=
  fun jk => v (point A B C (j₀ + jk.1.val) (k₀ + jk.2.val))

variable {v : ZMod m → ι → ℂ} {A B C : ZMod m} {x : Fin 3 × ι → ℂ}

theorem window_row (hx : (scaled v T A B C).mulVec x = 0)
    {j k : ℕ} (hj : j ≤ 8*T) (hk : k ≤ 8*T) (a : Fin T × Fin T) :
    let u := square v T j k A B C a
    ((8*T : ℕ) : ℂ) * evaluate u (block x 0) +
      ((j+a.1.val : ℕ) : ℂ) * evaluate u (block x 1) +
      ((k+a.2.val : ℕ) : ℂ) * evaluate u (block x 2) = 0 :=
  kernel_row hx (j := j+a.1.val) (k := k+a.2.val) (by omega) (by omega)

omit [DecidableEq ι] in
theorem energy_linear {κ : Type*} [Fintype κ] {w a b : ℝ} (hw : 0 ≤ w)
    (R : κ → ι → ℂ) (x y z : ι → ℂ)
    (h : ∀ i, 32 * ‖evaluate (R i) x‖^2 ≤
      a * ‖evaluate (R i) y‖^2 + b * ‖evaluate (R i) z‖^2) :
    32 * energy w R x ≤ a * energy w R y + b * energy w R z := by
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_add_distrib,← mul_sum] at he
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left he hw]

theorem low_window (hT : 0 < T) (hx : (scaled v T A B C).mulVec x = 0)
    {w : ℝ} (hw : 0 ≤ w) :
    let R := square v T 0 0 A B C
    32 * energy w R (block x 0) ≤
      1 * energy w R (block x 1) + 1 * energy w R (block x 2) := by
  apply energy_linear hw
  intro i
  have h := window_row hx (Nat.zero_le _) (Nat.zero_le _) i
  have hs := row_axis (a := 1) (b := 1) hT le_rfl (by omega) (by omega) h
  simpa only [Nat.cast_one,one_pow] using hs

private theorem swap12 {X Y Z : ℂ} (h : X + Y + Z = 0) : Y + X + Z = 0 := by
  rwa [add_comm Y X]

private theorem swap31 {X Y Z : ℂ} (h : X + Y + Z = 0) : Z + X + Y = 0 := by
  rwa [add_assoc,add_comm Z]

theorem right_window (hT : 0 < T) (hx : (scaled v T A B C).mulVec x = 0)
    {w : ℝ} (hw : 0 ≤ w) :
    let R := square v T (8*T) 0 A B C
    32 * energy w R (block x 1) ≤
      64 * energy w R (block x 0) + 1 * energy w R (block x 2) := by
  apply energy_linear hw
  intro i
  have h := swap12 (window_row hx le_rfl (Nat.zero_le _) i)
  have hs := row_axis (a := 8) (b := 1) hT (by omega) le_rfl (by omega) h
  norm_num at hs ⊢
  exact hs

theorem upper_window (hT : 0 < T) (hx : (scaled v T A B C).mulVec x = 0)
    {w : ℝ} (hw : 0 ≤ w) :
    let R := square v T 0 (8*T) A B C
    32 * energy w R (block x 2) ≤
      64 * energy w R (block x 0) + 1 * energy w R (block x 1) := by
  apply energy_linear hw
  intro i
  have h := swap31 (window_row hx (Nat.zero_le _) le_rfl i)
  have hs := row_axis (a := 8) (b := 1) hT (by omega) le_rfl (by omega) h
  norm_num at hs ⊢
  exact hs

end Unity.SampledRank
end
