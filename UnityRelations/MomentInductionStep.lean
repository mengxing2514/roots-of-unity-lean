module

public import UnityRelations.MomentInductionBounds

@[expose] public section

/-! Combining the estimates for frequent and sparse classes. -/
namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.RectangleEntropy
noncomputable section

variable {M : Moments} {B : List ℕ} {A D θ : ℝ} {p q l : ℕ}

private theorem absorb_error (hA : 1000 ≤ A) (hq : 1 ≤ q) :
    2 * inserted A q ≤ Real.exp (-A*q/4) * Real.exp (-A*q/20) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have htwo : 2 ≤ Real.exp (15/100*A*q) := by
    nlinarith only [hA,hqr,Real.add_one_le_exp (15/100*A*q)]
  refine (mul_le_mul_of_nonneg_right htwo (show 0 ≤ inserted A q from (Real.exp_pos _).le)).trans_eq ?_
  unfold inserted
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

private theorem budget_scale (A : ℝ) (B : List ℕ) (q : ℕ) (hp : 1 ≤ p) (l : ℕ) :
    budget A B (eta A (q :: B)) p ^ ((l : ℝ)/p) =
      target A B p ^ ((l : ℝ)/p) * Real.exp (Real.exp (-A*q/20) * l) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have he : budget A B (eta A (q :: B)) p =
      target A B p * Real.exp (Real.exp (-A*q/20) * p) := by
    rw [eta_cons,target,budget,budget,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have h₀ : 0 ≤ target A B p := by unfold target budget; positivity
  rw [he,Real.mul_rpow h₀ (Real.exp_pos _).le,← Real.exp_mul]
  congr 2
  field_simp

/-- For one specified set of exceptional positions the increment of
eta on adding q pays exactly for the contribution from nonzero shifts. -/
theorem heavy_bound {x y H : ℝ} (hA : 1000 ≤ A) (hqp : q ≤ p)
    (hl : 1 ≤ l) (hlq : 4*l ≤ q) (hm : 0 < B.prod)
    (hx : 0 ≤ x) (hx' : x ≤ target A B p) (hx1 : x ≤ 1)
    (hy : y ≤ inserted A q) (hh : 0 ≤ H)
    (h : H ^ (1/(p : ℝ)) ≤ x ^ ((l : ℝ)/p) + y * (1+x) ^ ((l : ℝ)/p)) :
    H ≤ budget A B (eta A (q :: B)) p ^ l := by
  have hp : 1 ≤ p := by omega
  have hp' : (0 : ℝ) < p := by positivity
  have hq : 1 ≤ q := by omega
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlq' : 4*(l : ℝ) ≤ q := by exact_mod_cast hlq
  have hfrac : (l : ℝ) / p ≤ 1 :=
    (div_le_iff₀ hp').mpr (by rw [one_mul]; exact_mod_cast (show l ≤ p by omega))
  let U := target A B p ^ ((l : ℝ)/p)
  let δ := Real.exp (-A*q/20)
  have hu : 0 ≤ U := by unfold U target budget; positivity
  have hd : 0 < δ := Real.exp_pos _
  have hu' : Real.exp (-A*q/4) ≤ U := by
    have hz : Real.exp (-A*p) ≤ target A B p := budget_lower hm (eta_nonneg _ _)
    calc
      _ ≤ Real.exp (-A * l) := Real.exp_le_exp.mpr (by nlinarith only [hA,hlq'])
      _ = Real.exp (-A*p) ^ ((l : ℝ)/p) := by
        rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ U := Real.rpow_le_rpow (Real.exp_pos _).le hz (by positivity)
  have herr : 2 * inserted A q ≤ U * δ :=
    (absorb_error hA hq).trans (mul_le_mul_of_nonneg_right hu' hd.le)
  have hex : 1 + δ ≤ Real.exp (δ*l) := by
    linarith only [Real.add_one_le_exp (δ*l),mul_le_mul_of_nonneg_left hl' hd.le]
  have hn : H ^ (1/(p : ℝ)) ≤ budget A B (eta A (q :: B)) p ^ ((l : ℝ)/p) := by
    rw [budget_scale A B q hp l]
    calc
      _ ≤ _ := h
      _ ≤ U + inserted A q * 2 := add_le_add (Real.rpow_le_rpow hx hx' (by positivity))
        (mul_le_mul hy (one_add_rpow_le_two hx hx1 hfrac)
          (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
      _ ≤ U * (1 + δ) := by linarith only [herr]
      _ ≤ _ := mul_le_mul_of_nonneg_left hex hu
  have he := pow_le_pow_left₀ (Real.rpow_nonneg hh _) hn p
  have hz : 0 ≤ budget A B (eta A (q :: B)) p := by unfold budget; positivity
  rwa [one_div,Real.rpow_inv_natCast_pow hh (by omega),← Real.rpow_mul_natCast hz,
    div_mul_cancel₀ _ hp'.ne',Real.rpow_natCast] at he

/-- Both estimates on the rounded exponent follow from the same cutoff. -/
theorem order_bounds (hθ : 0 < θ) (hθ' : θ ≤ 1) (hlarge : 128 ≤ θ * (q : ℝ)) :
    fraction θ * (q : ℝ) ≤ momentOrder q θ ∧ q ≤ 2 * momentOrder q θ ∧
      4 * momentOrder q θ ≤ 3 * q := by
  have hlo := order_lower q hlarge
  have hhi := order_upper q hθ.le
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨by unfold fraction; linarith only [hlo],?_,?_⟩
  · exact_mod_cast (show (q : ℝ) ≤ 2 * (momentOrder q θ : ℝ) by linarith only [hlo,hlarge])
  · exact_mod_cast (show 4 * (momentOrder q θ : ℝ) ≤ 3 * (q : ℝ) by
      linarith only [hhi,mul_le_mul_of_nonneg_right hθ' hq,hq])

/-- One induction step from the actual Minkowski and grid inequalities,
the inserted lower moment, the deletion estimate and the pointwise bound. -/
theorem induction_step {V : List ℕ → ℝ} {H : ℕ → ℝ} {S Z : ℝ}
    (hsplit : Split M V θ B q p H S Z)
    (hD : 1 ≤ D) (hA : 1000*(D+1) ≤ A) (hq : 2 ≤ q) (hp : q ≤ p)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hlarge : 128 ≤ θ * (q : ℝ))
    (hm : 0 < B.prod) (hsize : Real.log (B.prod : ℝ) ≤ D * (p : ℝ))
    (heta : eta A (q :: B) ≤ 1) (hdelete : M.E B p ≤ target A B p)
    (hinsert : M.E B (momentOrder q θ) ≤ inserted A q)
    (hmono : ∀ s : ℕ, momentOrder q θ ≤ s → M.E B s ≤ M.E B (momentOrder q θ))
    (hpoint : V B ≤ Real.exp (-(9/10)*A)) :
    M.E (q :: B) p ≤ target A (q :: B) p := by
  let z := budget A B (eta A (q :: B)) p
  have hA' : 1000 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hz : 0 ≤ z := by unfold z budget; positivity
  have hfast : z ≤ fast A p := budget_fast hm heta hD hA hsize
  have hsmall : 2 * (q : ℝ) * z ≤ 1 :=
    (mul_le_mul_of_nonneg_left hfast (by positivity)).trans (fast_small hA' hp)
  have he : eta A B ≤ 1 := by
    rw [eta_cons] at heta
    linarith only [heta,Real.exp_pos (-A*q/20)]
  have h₁ : M.E B p ≤ 1 :=
    hdelete.trans ((budget_fast hm he hD hA hsize).trans (fast_le_one hA0 p))
  have hr := (order_bounds hθ hθ' hlarge).2.2
  have hh : (∑ l ∈ Finset.Icc 1 (q/4), (q.choose l : ℝ) * H l) ≤ 2 * (q : ℝ) * z := by
    refine le_trans (Finset.sum_le_sum ?_) (sum_choices hz hsmall)
    intro l hl
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hl
    have hq' : 4*l ≤ q := by omega
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact heavy_bound hA' hp hlo hq' hm (M.nonneg _ _) hdelete h₁
      ((hmono (q-l) (by omega)).trans hinsert)
      (hsplit.heavy_nonneg l hlo hq') (hsplit.minkowski l hlo hq')
  have hs : S ≤ Real.exp (-(2*A)*p) := by
    refine grid_decay hA' (by omega : 1 ≤ q) hp hθ hlarge hsplit.sparse_nonneg
      hsplit.grid_nonneg (M.nonneg _ _) hinsert hsplit.norm ?_
    intro hZ
    obtain ⟨s,hs,he'⟩ := hsplit.entropy hZ
    exact ⟨s,hs (9/10*A) (by positivity) (by rwa [neg_mul] at hpoint),he'⟩
  have hsz : S ≤ z :=
    hs.trans ((Real.exp_le_exp.mpr (by
      linarith only [mul_nonneg hA0 (Nat.cast_nonneg p : (0:ℝ) ≤ _)] :
      -(2*A)*p ≤ -A*(p : ℝ))).trans (budget_lower hm (eta_nonneg A (q :: B))))
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq3 : 2 * (q : ℝ) + 1 ≤ (q : ℝ)^3 := by
    nlinarith only [hq',mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg (q : ℝ))]
  rw [target_cons]
  refine hsplit.cover.trans ((add_le_add hh hsz).trans ?_)
  change 2 * (q : ℝ) * z + z ≤ (q : ℝ)^3 * z
  linarith only [mul_le_mul_of_nonneg_right hq3 hz]

end
end Unity.MomentInduction
