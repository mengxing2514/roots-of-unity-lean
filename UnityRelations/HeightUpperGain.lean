module

public import UnityRelations.HeightUpperMoment
public import UnityRelations.HeightUpperFloor

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Rough

open Unity.Correlation Finset
open scoped Classical

open Unity.MomentInsertion Unity.MergedAxes Unity.MomentInduction Unity.EntropyGain
open Unity.PrimeProducts

/-! In a list of rough axes the product of the density factors is
smaller by the factor contributed by the reserved primes. -/

variable {g : Guard} {D A : ℝ} {B : List ℕ} {q : ℕ}

private theorem gain_budget (hD : 1 ≤ D) (haxes : AxisEstimates theta D)
    (hb : g.Holds B) (hq : peak B ≤ q) (hzq : g.z ≤ q) {t : ℝ}
    (ht : Model.gainFactor * t * D ≤ Real.log (g.z : ℝ) / 4) :
    Model.gainFactor * (t * (B.prod : ℝ)) ≤
      ((B.map (fun p => (p - 1 : ℕ))).prod : ℝ) * Real.log (2 * q) := by
  let d := (B.map (fun p => (p - 1 : ℕ))).prod
  let m := (pad g.z).prod
  let r := ((pad g.z).map (fun p => (p - 1 : ℕ))).prod
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast Model.rank_product_pos (hb.allowed.axes (half_lt_fraction theta_pos))
  have hr : 0 < (r : ℝ) := by
    exact_mod_cast Model.rank_product_pos (B := pad g.z)
      (fun p hp => le_trans (by decide : 2 ≤ 3) (g.pad_mem hp).2.1)
  have hpos : 0 < D := zero_lt_one.trans_le hD
  have hpeak : peak (B ++ pad g.z) ≤ q := by
    refine peak_le_of_forall ((peak_pos _).trans hq) ?_
    intro p h
    rcases List.mem_append.mp h with h | h
    · exact (le_peak h).trans hq
    · exact (g.pad_mem h).2.2.trans hzq
  have hu := (haxes _ hb.padded _ hpeak).2
  rw [List.map_append, List.prod_append, List.prod_append,
    Nat.cast_mul, Nat.cast_mul] at hu
  have hl : Model.gainFactor * t * D ≤ (m : ℝ) / r := ht.trans g.pad_rank
  have hf := (div_le_iff₀ (mul_pos hd hr)).mp hu
  change Model.gainFactor * (t * (B.prod : ℝ)) ≤ d * Real.log (2 * q)
  apply le_of_mul_le_mul_right _ (mul_pos hpos hr)
  linarith only [hf, mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hl)
    (Nat.cast_nonneg B.prod : (0:ℝ) ≤ _)]

theorem build_regime (M : Model) [Module.Free ℤ M.G] [Module.Finite ℤ M.G]
    (hD : 1 ≤ D) (hA : 1000*(D+1) ≤ A) (haxes : AxisEstimates theta D)
    (hb : ListBounds theta D A) (hh : ∀ i, M.t i ≤ 1/2)
    (hgen : AddSubgroup.closure (Set.range M.a) = ⊤)
    (gg : ∀ L : List ℕ, GGMT (M.run L).G)
    (hcost : Model.gainFactor * (∑ i, M.t i) * D ≤ Real.log (g.z : ℝ) / 4)
    (h0 : ∀ p : ℕ, g.z ≤ p → M.moments.E [] p ≤ Real.exp (-A*p))
    (hpeak : M.peakValue [] ≤ Real.exp (-(9/10)*A)) :
    Regime g M D A := by
  refine ⟨hD, hA, hb, h0, hpeak, ?_⟩
  intro T d p hT hmax hp
  have hB := hT.tail.tail
  have hd := hT.tail.lower d (List.mem_cons_self ..)
  let := M.run_finite T
  apply M.grid_estimate hgen T d p hT.allowed hp
  refine axisRank_gain (M.run T).a (M.run T).t_pos
    (M.run_half hh T) (M.run_generates hgen T) (M.run_doubles T)
    (gg T) (Model.rank_product_pos (hB.allowed.axes (half_lt_fraction theta_pos)))
    (M.run_axisRank T) (g.z_ge.trans hd) ?_
  rw [M.run_sum (Model.allowed_ne_zero hB.allowed)]
  exact gain_budget hD haxes hB hmax hd hcost

open Unity.HeightUpper.Harmonic

theorem raw_total (b : Band) :
    (∑' x, F b.M.a b.M.t x) = ((b.U : ℝ) / b.L) ^ 2 := by
  rw [tsum_F b.M.a b.M.t_nonneg b.M.t_lt_one, Finset.prod_pow]
  exact congrArg (fun x : ℝ => x ^ 2) (telescope b.Lgt.le b.LltU.le)

private theorem at_origin (b : Band) (hp : 2 ≤ q) (hA : 1000 ≤ A)
    (hpeak : 6 / (b.K : ℝ) ≤ Real.exp (-4*A)) (hm : 3*b.K*b.H ≤ q) :
    b.M.moments.E [] q ≤ Real.exp (-A * q) := by
  have hq : 0 < q := by omega
  let f := b.M.f
  let c := Real.exp (-4*A)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hF : 1 ≤ F b.M.a b.M.t 0 := one_le_F_zero _ b.M.t_nonneg b.M.t_lt_one
  rw [b.M.moments_E (by simp) hq]
  change (∑' x : b.M.G, if x = 0 then 0 else f x ^ q) ≤ _
  have hh (x : b.M.G) :
      (if x = 0 then 0 else f x ^ q) ≤ c ^ (q-1) * F b.M.a b.M.t x := by
    have hf : f x ≤ F b.M.a b.M.t x :=
      div_le_self (F_nonneg _ b.M.t_nonneg _) hF
    split
    · exact mul_nonneg (pow_nonneg hc _) (F_nonneg _ b.M.t_nonneg _)
    next hx =>
      rw [show f x ^ q = f x ^ (q-1) * f x by rw [← pow_succ, Nat.sub_add_cancel hq]]
      exact mul_le_mul (pow_le_pow_left₀ (b.M.normal.nonneg _)
        ((b.peak x hx).trans hpeak) _) hf (b.M.normal.nonneg _) (pow_nonneg hc _)
  have hs := ((summable_F b.M.a b.M.t_nonneg b.M.t_lt_one).hasSum).mul_left (c ^ (q-1))
  rw [raw_total] at hs
  have hn (x : b.M.G) : 0 ≤ if x = 0 then 0 else f x ^ q := by
    split <;> [exact le_rfl; exact pow_nonneg (b.M.normal.nonneg _) _]
  refine (hasSum_le hh (Summable.of_nonneg_of_le hn hh hs.summable).hasSum hs).trans ?_
  have hk := b.Kpos
  have hhh := b.Hpos
  have hm' : 3 * (b.K : ℝ) * b.H ≤ q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < 3 * b.K * b.H := by positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hp
  rw [b.Udiv, ← Real.exp_log (sq_pos_of_pos hm0), Real.log_pow]
  unfold c
  rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hq, Nat.cast_one, Nat.cast_ofNat]
  exact Real.exp_le_exp.mpr (by nlinarith only [hA, hq', hm', Real.log_le_sub_one_of_pos hm0])

theorem harmonic_regime (b : Band) (hD : 1 ≤ D) (hA : 1000*(D+1) ≤ A)
    (haxes : AxisEstimates theta D) (hb : ListBounds theta D A)
    (gg : ∀ L : List ℕ, GGMT (b.M.run L).G)
    (hpeak : 6 / (b.K : ℝ) ≤ Real.exp (-4*A))
    (hsize : 3 * b.K * b.H ≤ g.z)
    (hcost : Model.gainFactor * Real.log (3 * b.K * b.H : ℝ) * D ≤ Real.log (g.z : ℝ) / 4) :
    Regime g b.M D A := by
  let : Module.Free ℤ b.M.G := (inferInstance : Module.Free ℤ ℤ)
  let : Module.Finite ℤ b.M.G := (inferInstance : Module.Finite ℤ ℤ)
  refine build_regime b.M hD hA haxes hb b.half b.generated gg ?_ ?_ ?_
  · have hs := b.sum_le
    rw [b.Udiv] at hs
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs Model.gainFactor_pos.le)
      (by linarith only [hD] : 0 ≤ D)).trans hcost
  · intro p hp
    exact at_origin b (by have := g.z_ge; omega) (by linarith only [hA, hD]) hpeak
      (hsize.trans hp)
  · apply b.M.peakValue_le [] (Real.exp_pos _).le
    intro x hx
    exact (b.peak x hx).trans (hpeak.trans
      (Real.exp_le_exp.mpr (by linarith only [hA, hD])))

end Unity.HeightUpper.Rough
end
