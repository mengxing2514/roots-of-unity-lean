module

public import UnityRelations.LeafShiftCompare
public import UnityRelations.CorrelationMaximum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Geometric weights for the old coefficients -/

@[expose] public section
noncomputable section
namespace Unity.LeafPotential
open Unity.Correlation Unity.LeafShift Finset
open scoped Classical

variable {ι G J : Type*} [Fintype ι] [AddCommGroup G] {P : ℕ}

/-- Both signs of each free integer receive the same geometric weight. -/
def rate (P : ℕ) : ℝ := 1 - 1 / (P : ℝ)^6

def t (P : ℕ) (_ : ι) : ℝ := rate P

def E (a : ι → G) (P : ℕ) (x : G) : ℝ :=
  Real.log (F a (t P) 0) - Real.log (F a (t P) x)

def delta (a : ι → G) (b : ι → ℂ) (P : ℕ) : ℝ :=
  -Real.log (prob a b (t P) 0 0)

def col (a : ι → G) (b : ι → ℂ) (Q : J → ℂ) : ι ⊕ J → G × ℂ :=
  Sum.elim (joint a b) (fun j => (0, Q j))

def free (a : ι → G) (J : Type*) : ι ⊕ J → G :=
  Sum.elim a (fun _ => 0)

theorem rate_pos (hP : 2 ≤ P) : 0 < rate P := by
  have h : (1 : ℝ) < P := by exact_mod_cast (show 1 < P from hP)
  have h6 : 1 < (P : ℝ)^6 := one_lt_pow₀ h (by decide)
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h6)).mpr h6)

theorem rate_lt_one (hP : 2 ≤ P) : rate P < 1 := by
  have h : 0 < P := by omega
  exact sub_lt_self _ (by positivity)

omit [Fintype ι] in
theorem t_pos (hP : 2 ≤ P) (i : ι) : 0 < t P i := rate_pos hP

omit [Fintype ι] in
theorem t_nonneg (hP : 2 ≤ P) (i : ι) : 0 ≤ t P i := (rate_pos hP).le

omit [Fintype ι] in
theorem t_lt_one (hP : 2 ≤ P) (i : ι) : t P i < 1 := rate_lt_one hP

theorem F_origin (a : ι → G) (hP : 2 ≤ P) : 0 < F a (t P) 0 :=
  origin_pos a (t_nonneg hP) (t_lt_one hP)

theorem E_nonneg (a : ι → G) (hP : 2 ≤ P) {x : G} (hx : 0 < F a (t P) x) :
    0 ≤ E a P x :=
  sub_nonneg.mpr (Real.log_le_log hx (F_le_F_zero a (t_nonneg hP) (t_lt_one hP) x))

theorem delta_nonneg (a : ι → G) (b : ι → ℂ) (hP : 2 ≤ P) : 0 ≤ delta a b P :=
  neg_nonneg.mpr (Real.log_nonpos (prob_zero_pos a b (t_nonneg hP) (t_lt_one hP)).le
    (prob_le_one a b (t_nonneg hP) (t_lt_one hP) (F_origin a hP) 0))

end Unity.LeafPotential
end
