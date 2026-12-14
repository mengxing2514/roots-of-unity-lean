module

public import UnityRelations.GrowthPacking
public import UnityRelations.GrowthOrdered
public import UnityRelations.GrowthRotation
public import UnityRelations.MarkedFamily

@[expose] public section

/-!
# Lower bounds from the finite marked family

The finite family forces at least one coefficient to have a root larger
than 59/20. Packing this coefficient gives the two lower bounds at every
sufficiently large length, independently of an exponential upper bound.
-/

namespace Unity.Growth
open Filter Topology
noncomputable section

/-- The marked words have no repeated entries, so the same finite
certificate applies to both counting measures. -/
theorem strict_count_rate (w : Bool) (hu : Upper (count w)) :
    59/20 < rate (count w) := by
  obtain ⟨n,hn,F,hF⟩ := Marked.exists_family
  have hA : ∀ s ∈ F.words, s ∈ words s.card := by
    intro s hs
    obtain ⟨hr,hf,he,_⟩ := F.good s hs
    exact mem_words.mpr ⟨rfl,fun z hz => ⟨n,hn,hr z hz⟩,he,hf⟩
  refine strict_rate_of_finite (count_nonneg w) hu (seriesPart_continuous w F.words)
    (power_dom w F.words hA) (hF.trans_eq ?_)
  symm
  exact Finset.sum_congr rfl fun s hs => by rw [coeff_nodup w (F.good s hs).2.2.2,one_mul]

/-- If every positive-index root were at most 59/20, that very bound
would justify taking their supremum in the preceding argument. -/
theorem exists_large_root (w : Bool) :
    ∃ d : ℕ, 2 ≤ d ∧ 1 ≤ count w d ∧ 59/20 < root (count w) d := by
  have h : ∃ d : ℕ, 1 ≤ d ∧ 59/20 < root (count w) d := by
    by_contra! he
    have hu : Upper (count w) := by
      refine ⟨59/20,by norm_num,?_⟩
      intro n hn
      have hnn : 0 ≤ root (count w) n := Real.rpow_nonneg (count_nonneg w n) _
      have hb := pow_le_pow_left₀ hnn (he n hn) n
      rwa [root,one_div,Real.rpow_inv_natCast_pow (count_nonneg w n) (by omega)] at hb
    apply (strict_count_rate w hu).not_ge
    refine csSup_le ⟨root (count w) 1,1,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    exact he n hn
  obtain ⟨d,hd,hr⟩ := h
  have hc : 1 < count w d := by
    by_contra! hc
    have hl : root (count w) d ≤ 1 := Real.rpow_le_one (count_nonneg w d) hc (by positivity)
    linarith
  have hd' : 2 ≤ d := by
    by_contra! h
    have : d = 1 := by omega
    exact (count_one_le w).not_gt (this ▸ hc)
  exact ⟨d,hd',hc.le,hr⟩

/-- A base strictly between 59/20 and the root at d absorbs both a
shift in length and division by the number of possible marks. -/
theorem shifted_lower (w : Bool) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) * (59/20 : ℝ)^k ≤ count w (k-1) := by
  obtain ⟨d,hd,hc,hr⟩ := exists_large_root w
  obtain ⟨y,hy,hy'⟩ := exists_between hr
  have hy₀ : 0 ≤ y := by linarith
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp
    (eventually_above (count_nonneg w) (packing_of_directions (direction_packing w)) hd hc hy')
  let a : ℕ → ℝ := fun k => y^(k-1) / k
  have ha : ∀ k, 0 ≤ a k := fun k => div_nonneg (pow_nonneg hy₀ _) (Nat.cast_nonneg _)
  have ht : Tendsto (root (fun n : ℕ => y^n)) atTop (𝓝 y) := by
    refine (tendsto_const_nhds (x := y)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [root,one_div,Real.pow_rpow_inv_natCast hy₀ hn.ne']
  have hs : Tendsto (root a) atTop (𝓝 y) := by
    refine shifted_tendsto (fun n => pow_nonneg hy₀ n) ha ht ?_
    intro n _
    rw [show a (n+1) = y^n / ((n : ℝ)+1) by simp [a]]
    exact ⟨div_le_self (pow_nonneg hy₀ _) (by simp),
      (mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)).symm.le⟩
  filter_upwards [eventually_ge_pow ha hs (by norm_num) hy,eventually_ge_atTop (N₀+2)]
    with k hk hn
  have hcoeff := pow_le_pow_left₀ hy₀ (hN (k-1) (by omega)).le (k-1)
  rw [root,one_div,Real.rpow_inv_natCast_pow (count_nonneg w _) (by omega)] at hcoeff
  rw [mul_comm]
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ((le_div_iff₀ hk₀).mp hk).trans hcoeff

/-- Both estimates hold for all sufficiently large k without any
assumption on the size of the representation counts. -/
theorem uniform_lower :
    ∀ᶠ k : ℕ in atTop, (59/20 : ℝ)^k ≤ N k ∧
      ((k-1).factorial : ℝ) * (59/20 : ℝ)^k ≤ Mone k := by
  filter_upwards [shifted_lower true,eventually_gt_atTop (0 : ℕ)] with k hk hk₀
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  rw [Nat.succ_eq_add_one] at hk ⊢
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hk
  rw [Nat.add_sub_cancel,ordered_count]
  refine ⟨le_of_mul_le_mul_left (hk.trans ((count_le_unweighted true n).trans
    (rotation_bounds n).2)) (by positivity),mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩
  exact (le_mul_of_one_le_left (by positivity) (by simp : (1 : ℝ) ≤ n+1)).trans hk

end
end Unity.Growth
