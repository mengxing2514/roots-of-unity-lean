module

public import UnityRelations.ProgressionVarianceDefs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A lower bound for the number of generating pairs. Representatives
are chosen in [1,m]. Ordinary coprime pairs suffice by Bézout. -/

@[expose] public section
noncomputable section

open Finset

namespace Unity.ProgressionVariance

private def mults (m d : ℕ) := (Icc 1 m).filter fun n => d ∣ n

private theorem mults_le (m d : ℕ) (hd : 0 < d) :
    (mults m d).card ≤ m / d := by
  have hm : Set.MapsTo (fun n => n / d) (mults m d) (Icc 1 (m/d)) := by
    intro n hn
    obtain ⟨he, hv⟩ := mem_filter.mp hn
    obtain ⟨hn', he'⟩ := mem_Icc.mp he
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn' hv) hd, Nat.div_le_div_right he'⟩
  have hi : Set.InjOn (fun n => n / d) (mults m d : Set ℕ) := by
    intro x hx y hy e
    have h := congrArg (fun t => d * t) e
    change d * (x / d) = d * (y / d) at h
    rwa [Nat.mul_div_cancel' (mem_filter.mp hx).2, Nat.mul_div_cancel' (mem_filter.mp hy).2] at h
  simpa [Nat.card_Icc] using card_le_card_of_injOn _ hm hi

private def pairs (m d : ℕ) := mults m d ×ˢ mults m d

private theorem pairs_bound (m d : ℕ) (hd : 0 < d) :
    ((pairs m d).card : ℝ) ≤ (m : ℝ)^2 / (d : ℝ)^2 := by
  have hle : (mults m d).card * d ≤ m := (Nat.le_div_iff_mul_le hd).mp (mults_le m d hd)
  rw [pairs, card_product, ← pow_two, le_div_iff₀ (by positivity), Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) 2

private theorem reciprocal_tail (n : ℕ) :
    (∑ i ∈ range n, 1 / ((i : ℝ)+3)^2) ≤ 1/2 - 1 / ((n : ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, show (n:ℝ)+1+2 = n + 3 by ring]
    have hu : 1 / ((n : ℝ)+3)^2 ≤ 1 / ((n : ℝ)+2) - 1 / ((n : ℝ)+3) := by
      have h₂ : 0 < (n : ℝ)+2 := by positivity
      have h₃ : 0 < (n : ℝ)+3 := by positivity
      field_simp
      linarith
    linarith only [ih, hu]

private theorem bad_union (m : ℕ) :
    (((pairs m 2 ∪ (range m).biUnion (fun i => pairs m (i+3))).card : ℕ) : ℝ) ≤
      3 * (m : ℝ)^2 / 4 := by
  have hcard : (pairs m 2 ∪ (range m).biUnion (fun i => pairs m (i+3))).card ≤
      (pairs m 2).card + ∑ i ∈ range m, (pairs m (i+3)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have hsum : (∑ i ∈ range m, ((pairs m (i+3)).card : ℝ)) ≤
      (m : ℝ)^2 * ∑ i ∈ range m, 1 / ((i : ℝ) + 3)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [Nat.cast_add, Nat.cast_ofNat, mul_one_div] using pairs_bound m (i+3) (by omega)
  have htwo : ((pairs m 2).card : ℝ) ≤ (m : ℝ)^2 / 4 := by
    have h := pairs_bound m 2 (by decide)
    norm_num at h
    exact h
  have htail : (∑ i ∈ range m, 1 / ((i : ℝ)+3)^2) ≤ 1/2 :=
    (reciprocal_tail m).trans (sub_le_self _ (by positivity))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_sum]
  linarith only [htwo, hsum, mul_le_mul_of_nonneg_left htail (sq_nonneg (m : ℝ))]

private theorem coprime_card (m : ℕ) :
    m^2 ≤ 4 * ((((Icc 1 m) ×ˢ (Icc 1 m)).filter
      (fun x => Nat.Coprime x.1 x.2)).card) := by
  let W := (Icc 1 m) ×ˢ (Icc 1 m)
  let R (x : ℕ × ℕ) := Nat.Coprime x.1 x.2
  have sub : W.filter (fun a => ¬R a) ⊆
      pairs m 2 ∪ (range m).biUnion (fun i => pairs m (i+3)) := by
    intro a ha
    obtain ⟨hw, hn⟩ := mem_filter.mp ha
    obtain ⟨hx, hy⟩ := mem_product.mp hw
    let d := Nat.gcd a.1 a.2
    have h₁ : d ≠ 1 := hn
    have h₂ : 0 < d := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hx).1
    have hle : d ≤ m :=
      (Nat.le_of_dvd (mem_Icc.mp hx).1 (Nat.gcd_dvd_left _ _)).trans (mem_Icc.mp hx).2
    have hp : a ∈ pairs m d :=
      mem_product.mpr ⟨mem_filter.mpr ⟨hx, Nat.gcd_dvd_left _ _⟩,
        mem_filter.mpr ⟨hy, Nat.gcd_dvd_right _ _⟩⟩
    by_cases he : d = 2
    · exact mem_union_left _ (he ▸ hp)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨d-3, mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel (by omega : 3 ≤ d)]⟩)
  have hu := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)).trans (bad_union m)
  have ht : (W.filter R).card + (W.filter (fun a => ¬R a)).card = m^2 := by
    rw [card_filter_add_card_filter_not]
    simp [W, Nat.card_Icc, sq]
  have ht' : ((W.filter R).card : ℝ) + (W.filter (fun a => ¬R a)).card = (m : ℝ)^2 := by
    exact_mod_cast ht
  have hc : (m : ℝ)^2 ≤ 4 * (W.filter R).card := by linarith only [ht', hu]
  exact_mod_cast hc

private theorem cast_on_interval (m : ℕ) [NeZero m] :
    Set.InjOn (fun x : ℕ => (x : ZMod m)) (Icc 1 m : Finset ℕ) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
  change (a : ZMod m) = (b : ZMod m) at he
  have he' : ((a-1 : ℕ) : ZMod m) = ((b-1 : ℕ) : ZMod m) := by
    rw [Nat.cast_sub ha₁, Nat.cast_sub hb₁, he]
  have hv := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt (by omega : a-1 < m),
    ZMod.val_natCast_of_lt (by omega : b-1 < m)] at hv
  omega

/-- At least a quarter of all ordered pairs generate the unit ideal. -/
theorem good_card (m : ℕ) [NeZero m] :
    m^2 ≤ 4 * ((univ : Finset (ZMod m × ZMod m)).filter (fun p => Good p.1 p.2)).card := by
  refine (coprime_card m).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
    (fun z => ((z.1 : ZMod m), (z.2 : ZMod m))) ?_ ?_))
  · intro a ha
    obtain ⟨_, h⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hz := Nat.gcd_eq_gcd_ab a.1 a.2
    rw [h.gcd_eq_one, Nat.cast_one] at hz
    have he := congrArg (Int.castRingHom (ZMod m)) hz
    refine ⟨(Nat.gcdA a.1 a.2 : ZMod m), (Nat.gcdB a.1 a.2 : ZMod m), ?_⟩
    simp only [map_one, map_add, map_mul, map_natCast, Int.coe_castRingHom] at he
    rw [mul_comm, mul_comm _ (a.2 : ZMod m)]
    exact he.symm
  · intro x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hy₁, hy₂⟩ := mem_product.mp (mem_filter.mp hy).1
    exact Prod.ext (cast_on_interval m hx₁ hy₁ (congrArg Prod.fst he))
      (cast_on_interval m hx₂ hy₂ (congrArg Prod.snd he))

end Unity.ProgressionVariance
