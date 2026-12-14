module

public import UnityRelations.HeightUpperOrders
public import UnityRelations.FixedTheorem

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

/-! Uniform scalar support bound for the height cutoff. Integer labels
are included in the count. No restriction on the common order is needed
apart from the stated lower bound on each of its prime factors. -/

open Unity.HeightUpper.Rough Coarse

/-- The distribution has enough mass to count arrays of every total size
with one constant. Any finite sample is allowed, including a sample in
which the orders of the arrays are different. -/
def Weighted (C : ℕ) : Prop :=
  ∀ (H Y : ℕ), 1 ≤ H → (C*H)^C ≤ Y → ∀ (W : Finset (Word ℤ)),
    (∀ s ∈ W, ∃ m, RoughOrder Y m ∧ Block m s) →
      (∑ s ∈ W, ((C : ℝ)⁻¹) ^ (cost H s)) ≤ 1

def Bound (C : ℕ) : Prop :=
  ∀ H n Y : ℕ, 1 ≤ H → (C*H)^C ≤ Y →
    (Arrays H n Y).Finite ∧ (Arrays H n Y).ncard ≤ C^n

private theorem weighted (c : Choice) {C : ℕ} (hC : 6*c.K ≤ C) (hexp : c.s*c.d ≤ C)
    (hr : (C : ℝ)⁻¹ ≤ rate c.K * Real.exp (-1)) : Weighted C := by
  intro H Y hH hY W hW
  have hK : 0 < c.K := by have := c.hK; omega
  have hbig : (6*c.K*H)^(c.s*c.d) ≤ Y := by
    exact ((Nat.pow_le_pow_right (by positivity : 0 < 6*c.K*H) hexp).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right H hC) C)).trans hY
  have hd : Dimension := Unity.dimension_bound
  have hA : ∀ s ∈ W, s ∈ Arrays H (W.sup (cost H)) Y := by
    intro s hs
    obtain ⟨m, hm, hb⟩ := hW s hs
    exact ⟨m, hm, hb, Finset.le_sup (f := cost H) hs⟩
  obtain ⟨m, hm, hw⟩ := common_order W hA
  refine (sum_le_sum (fun s _ => pow_le_pow_left₀ (by positivity) hr (cost H s))).trans ?_
  exact all_mass c hd hH ⟨hm.1,fun p hp hpm => hbig.trans (hm.2 p hp hpm)⟩ W
    (fun s hs => (hw s hs).1)

theorem exists_weighted : ∃ C : ℕ, 1 ≤ C ∧ Weighted C := by
  obtain ⟨c⟩ := exists_choice
  have hk : 0 < c.K := by have := c.hK; omega
  have hr := mul_pos (rate_pos hk) (Real.exp_pos (-1))
  obtain ⟨N,hN⟩ := exists_nat_gt (rate c.K * Real.exp (-1))⁻¹
  let C := 6*c.K + c.s*c.d + N
  have hc : 1 ≤ C := by unfold C; omega
  have hlt : 0 < (C : ℝ) := by exact_mod_cast hc
  refine ⟨C, hc, weighted c (by unfold C; omega) (by unfold C; omega) ?_⟩
  exact (inv_le_comm₀ hlt hr).mpr
    (hN.le.trans (by exact_mod_cast (show N ≤ C by unfold C; omega)))

theorem Weighted.sample {C H n Y : ℕ} (hw : Weighted C) (hc : 1 ≤ C)
    (hH : 1 ≤ H) (hY : (C*H)^C ≤ Y) (W : Finset (Word ℤ))
    (hW : ∀ s ∈ W, s ∈ Arrays H n Y) : W.card ≤ C ^ n := by
  have hc' : (1 : ℝ) ≤ C := by exact_mod_cast hc
  have hx : (0 : ℝ) < C := by linarith only [hc']
  have hb := hw H Y hH hY W (fun s hs => by
    obtain ⟨m, hm, hb, -⟩ := hW s hs
    exact ⟨m, hm, hb⟩)
  have he (s : Word ℤ) (hs : s ∈ W) :
      (C : ℝ)⁻¹ ^ n ≤ (C : ℝ)⁻¹ ^ cost H s := by
    obtain ⟨_, _, _, hs'⟩ := hW s hs
    exact pow_le_pow_of_le_one (inv_pos.mpr hx).le (inv_le_one_of_one_le₀ hc') hs'
  have h := (sum_le_sum he).trans hb
  rw [sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hx n), one_mul] at h
  exact_mod_cast h

theorem Weighted.bound {C : ℕ} (hw : Weighted C) (hc : 1 ≤ C) : Bound C := by
  intro H n Y hH hY
  have hfinite : (Arrays H n Y).Finite := by
    by_contra hinf
    obtain ⟨W, hs, he⟩ := Set.Infinite.exists_subset_card_eq hinf (C^n + 1)
    have hsmall := hw.sample hc hH hY W (n := n) (fun _ h => hs h)
    omega
  refine ⟨hfinite, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  exact hw.sample hc hH hY _ (fun _ hs => hfinite.mem_toFinset.mp hs)

/-- The exponential form of the scalar estimate used in the projection
argument. The constant and the power cutoff are absolute. -/
theorem scalar : ∃ C : ℕ, 1 ≤ C ∧ Weighted C ∧ Bound C := by
  obtain ⟨C, hc, h⟩ := exists_weighted
  exact ⟨C, hc, h, h.bound hc⟩

end Unity.HeightUpper.Scalar
end
