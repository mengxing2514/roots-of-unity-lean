module

public import UnityRelations.HeavyRowsMinkowski
public import UnityRelations.HeavyRowsSparse
public import UnityRelations.HeavyRowsHolder
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Partition the nonzero anchored classes by those with a frequent
value and those without one. The row positions determine which copy
of the same heavy p-th power sum is used. -/
noncomputable section
namespace Unity.HeavyRows

open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] {f : G → ℝ} {d p l : ℕ}
variable {y z : Fin d → G} {a b : G} {e : Finset (Fin (d + 1))}

@[simp] theorem mem_exceptional {i : Fin (d + 1)} :
    i ∈ exceptional y a ↔ labels y i ≠ a := by simp [exceptional]

theorem exceptional_pos (hy : y ≠ 0) (a : G) : 0 < (exceptional y a).card := by
  by_contra h
  have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
  have hall (i) : labels y i = a := by
    by_contra hi
    exact notMem_empty i (he ▸ mem_exceptional.mpr hi)
  have ha := (labels_zero y).symm.trans (hall 0)
  exact hy (funext fun i => (labels_succ y i).symm.trans ((hall i.succ).trans ha.symm))

/-- Subtract the frequent value and keep just the nonzero labels. -/
def compress (h : exceptional y a = e) : Fin e.card → Away G := fun i =>
  let j := e.equivFin.symm i
  ⟨labels y j - a, sub_ne_zero.mpr (mem_exceptional.mp (h.symm ▸ j.property))⟩

/-- The labels after translation are recovered at all positions, even the
omitted ones. The original anchor then determines the translation. -/
theorem compress_inj (hy : exceptional y a = e) (hz : exceptional z b = e)
    (h : compress hy = compress hz) : y = z := by
  have diff (i) : labels y i - a = labels z i - b := by
    by_cases hi : i ∈ e
    · have hh := congrArg Subtype.val (congrFun h (e.equivFin ⟨i, hi⟩))
      simpa only [compress, Equiv.symm_apply_apply] using hh
    · have hya : labels y i = a := by
        by_contra hne
        exact hi (hy ▸ mem_exceptional.mpr hne)
      have hzb : labels z i = b := by
        by_contra hne
        exact hi (hz ▸ mem_exceptional.mpr hne)
      rw [hya, hzb, sub_self, sub_self]
  have hab : a = b := by simpa using diff 0
  subst b
  funext i
  simpa using diff i.succ

/-- The compressed tuple has exactly the same translated product sum. -/
theorem compress_profile (f : G → ℝ) (hy : exceptional y a = e) :
    R f y = profile f (d + 1) (compress hy) := by
  unfold R profile
  rw [← (Equiv.addRight a).tsum_eq (fun x => ∏ i, f (x - labels y i))]
  refine tsum_congr fun x => ?_
  change (∏ i, f (x + a - labels y i)) = _
  rw [← e.prod_mul_prod_compl, kernel, mul_comm]
  have hc : ∏ i ∈ eᶜ, f (x + a - labels y i) = f x ^ (d + 1 - e.card) := by
    have hprod : ∏ i ∈ eᶜ, f (x + a - labels y i) = ∏ _i ∈ eᶜ, f x := by
      refine prod_congr rfl ?_
      intro i hi
      have hia : labels y i = a := by
        by_contra h
        exact (mem_compl.mp hi) (hy ▸ mem_exceptional.mpr h)
      rw [hia, add_sub_cancel_right]
    rw [hprod, prod_const, card_compl, Fintype.card_fin]
  rw [hc]
  have he : ∏ i ∈ e, f (x + a - labels y i) =
      ∏ j, f (x - (compress hy j).val) := by
    rw [← prod_coe_sort, ← e.equivFin.symm.prod_comp (fun i : e => f (x + a - labels y i))]
    exact prod_congr rfl fun i _ => by simp only [compress, sub_sub_eq_add_sub]
  rw [he]

def Matches (y : Fin d → G) (e : Finset (Fin (d + 1))) : Prop :=
  ∃ a : G, exceptional y a = e

theorem fixed_positions (hf : Normal f) (hp : 0 < p)
    (s : Finset (Fin d → G)) (he : e.card < d + 1) :
    (∑ y ∈ s, if Matches y e then R f y ^ p else 0) ≤ heavy f (d + 1) p e.card := by
  let t := s.filter (fun y => Matches y e)
  have ht (y : t) : Matches y.val e := (mem_filter.mp y.property).2
  let a (y : t) := Classical.choose (ht y)
  have hpos (y : t) : exceptional y.val (a y) = e := Classical.choose_spec (ht y)
  let key (y : t) := compress (hpos y)
  have hinj : Function.Injective key := by
    intro y z h
    exact Subtype.ext (compress_inj (hpos y) (hpos z) h)
  have hb := (heavy_summable hf hp he).sum_le_tsum (univ.image key)
    (fun y _ => pow_nonneg (profile_nonneg hf _ y) _)
  rw [sum_image hinj.injOn] at hb
  rw [← sum_filter, ← sum_coe_sort]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hb
  intro y _
  exact congrArg (fun x : ℝ => x ^ p) (compress_profile f (hpos y))

theorem fixed_card (hf : Normal f) (hp : 0 < p) (hl : l < d + 1)
    (s : Finset (Fin d → G)) :
    (∑ y ∈ s, ∑ e ∈ powersetCard l (univ : Finset (Fin (d + 1))),
      if Matches y e then R f y ^ p else 0) ≤
      ((d + 1).choose l : ℝ) * heavy f (d + 1) p l := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ powersetCard l (univ : Finset (Fin (d + 1))), heavy f (d + 1) p l := by
      refine sum_le_sum ?_
      intro e he
      have hc := (mem_powersetCard.mp he).2
      have h := fixed_positions hf hp s (show e.card < d + 1 by omega)
      rwa [hc] at h
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

private theorem cover_point (hf : Normal f) (p : ℕ) (y : Fin d → G) :
    (if y = 0 then 0 else R f y ^ p) ≤
      (∑ l ∈ Icc 1 ((d + 1) / 4), ∑ e ∈ powersetCard l (univ : Finset (Fin (d + 1))),
        if Matches y e then R f y ^ p else 0) +
        (if Sparse y then R f y ^ p else 0) := by
  let W (e : Finset (Fin (d + 1))) := if Matches y e then R f y ^ p else 0
  let S (l : ℕ) := ∑ e ∈ powersetCard l (univ : Finset (Fin (d + 1))), W e
  have hr := pow_nonneg (R_nonneg hf y) p
  have hw (e) : 0 ≤ W e := by unfold W; split; exacts [hr, le_rfl]
  have hs (l) : 0 ≤ S l := sum_nonneg fun e _ => hw e
  have hbig : 0 ≤ ∑ l ∈ Icc 1 ((d + 1) / 4), S l := sum_nonneg fun l _ => hs l
  have hsmall : 0 ≤ (if Sparse y then R f y ^ p else 0) := by split; exacts [hr, le_rfl]
  by_cases hy : y = 0
  · rw [ite_eq_left hy]
    exact add_nonneg hbig hsmall
  rw [ite_eq_right hy]
  by_cases hsp : Sparse y
  · rw [ite_eq_left hsp]
    exact le_add_of_nonneg_left hbig
  obtain ⟨a, ha⟩ := not_forall.mp hsp
  let e := exceptional y a
  have hmem : e.card ∈ Icc 1 ((d + 1) / 4) :=
    mem_Icc.mpr ⟨exceptional_pos hy a, le_of_not_gt ha⟩
  have he : e ∈ powersetCard e.card (univ : Finset (Fin (d + 1))) :=
    mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hmatch : Matches y e := ⟨a, rfl⟩
  calc
    _ = W e := (ite_eq_left hmatch).symm
    _ ≤ S e.card := single_le_sum (fun e _ => hw e) he
    _ ≤ ∑ l ∈ Icc 1 ((d + 1) / 4), S l := single_le_sum (fun l _ => hs l) hmem
    _ ≤ _ := le_add_of_nonneg_right hsmall

/-- The heavy contributions are counted once for each set of positions.
The remainder is precisely the sparse power sum. -/
theorem cover (hf : Normal f) (hp : 0 < p) :
    moment (R f (d := d)) p ≤
      (∑ l ∈ Icc 1 ((d+1)/4), ((d+1).choose l : ℝ) * heavy f (d+1) p l) + sparse f d p := by
  have hn (y : Fin d → G) : 0 ≤ if y = 0 then 0 else R f y ^ p := by
    split
    · exact le_rfl
    · exact pow_nonneg (R_nonneg hf _) _
  have he : moment (R f (d := d)) p =
      ∑' y : Fin d → G, if y = 0 then 0 else R f y ^ p := by
    refine tsum_congr fun y => ?_
    by_cases hy : y = 0 <;> simp [hy]
  rw [he]
  refine Real.tsum_le_of_sum_le hn fun s => ?_
  refine (sum_le_sum (fun y _ => cover_point hf p y)).trans ?_
  rw [sum_add_distrib, sum_comm]
  apply add_le_add
  · refine sum_le_sum ?_
    intro l hl
    have h := (mem_Icc.mp hl).2
    exact fixed_card hf hp (by omega) s
  · exact (sparse_summable hf d hp).sum_le_tsum s (fun y _ => by
      split
      · exact pow_nonneg (R_nonneg hf _) _
      · exact le_rfl)

/-- The denominator in the normalised recurrence can only reduce the moment. -/
theorem cover_normalized (hf : Normal f) (hp : 0 < p) :
    moment (fun y : Fin d → G => R f y / (1 + moment f (d + 1))) p ≤
      (∑ l ∈ Icc 1 ((d+1)/4), ((d+1).choose l : ℝ) * heavy f (d+1) p l) + sparse f d p := by
  have hden : 1 ≤ (1 + moment f (d + 1)) ^ p :=
    one_le_pow₀ (le_add_of_nonneg_right (moment_nonneg hf _))
  have hnum : 0 ≤ moment (R f (d := d)) p := by
    refine tsum_nonneg fun y => ?_
    split
    · exact le_rfl
    · exact pow_nonneg (R_nonneg hf _) _
  refine le_trans ?_ (cover hf hp)
  refine le_trans (le_of_eq ?_) (div_le_self hnum hden)
  unfold moment
  rw [← tsum_div_const]
  refine tsum_congr fun y => ?_
  by_cases hy : y = 0 <;> simp [hy, div_pow]

end Unity.HeavyRows
end
