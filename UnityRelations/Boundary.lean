module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Weighted boundaries of families of prime sets

A path starts at S and inserts missing primes of H in increasing order.
At a crossing from T to T ∪ {p}, the omitted set T ∖ S lies among the
primes of H smaller than p. Its reciprocal weight is the ratio d_S / d_T.
The powerset expansion then bounds the full weight carried by the edge.
-/

namespace Unity.Boundary

open Finset
noncomputable section

variable {H S T : Finset ℕ} {F : Finset (Finset ℕ)} {p : ℕ}

def weight (S : Finset ℕ) : ℝ := ∏ q ∈ S, ((q : ℝ) - 1)

def volume (F : Finset (Finset ℕ)) : ℝ := ∑ S ∈ F, weight S

def rank (F : Finset (Finset ℕ)) : ℕ := ∑ S ∈ F, ∏ q ∈ S, (q - 1)

def earlier (H : Finset ℕ) (p : ℕ) : Finset ℕ := H.filter (· < p)

def euler (H : Finset ℕ) : ℝ := ∏ q ∈ H, (1 - (q : ℝ)⁻¹)⁻¹

def jump (F : Finset (Finset ℕ)) (T : Finset ℕ) (p : ℕ) : ℝ :=
  |(if T ∈ F then (1 : ℝ) else 0) - (if insert p T ∈ F then 1 else 0)|

/-- The right hand side of the local determinant identity. -/
def boundary (H : Finset ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  ∑ p ∈ H, Real.log p * ∑ T ∈ (H.erase p).powerset, weight T * jump F T p

theorem earlier_succ (H : Finset ℕ) (p : ℕ) :
    earlier H (p+1) = if p ∈ H then insert p (earlier H p) else earlier H p := by
  ext q
  by_cases h : q = p
  · subst q
    by_cases hp : p ∈ H <;> simp [earlier,hp]
  · have he : q ≤ p ↔ q < p := by omega
    by_cases hp : p ∈ H <;> simp [earlier,hp,h,he]

/-- The least threshold at which the path is outside the family
gives a genuine edge. No closure assumption on the family is needed. -/
theorem first_exit (hS : S ⊆ H) (hin : S ∈ F) (hout : H ∉ F) :
    ∃ p ∈ H, ∃ T ∈ (H.erase p).powerset, S ∪ earlier H p = T ∧
      T ∈ F ∧ insert p T ∉ F ∧ ∀ m ≤ p, S ∪ earlier H m ∈ F := by
  have hex : ∃ n, S ∪ earlier H n ∉ F := by
    obtain ⟨n,hn⟩ := H.exists_nat_subset_range
    have he : earlier H n = H := filter_eq_self.mpr fun q hq => mem_range.mp (hn hq)
    exact ⟨n,by rwa [he,union_eq_right.mpr hS]⟩
  have hbad := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hbad
    exact hbad (by simpa [earlier] using hin)
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hbefore (m : ℕ) (hm : m ≤ p) : S ∪ earlier H m ∈ F := by
    by_contra h
    have := Nat.find_min' hex h
    omega
  have hprev := hbefore p le_rfl
  rw [hp,earlier_succ] at hbad
  have hpH : p ∈ H := by
    by_contra h
    rw [ite_eq_right h] at hbad
    exact hbad hprev
  rw [ite_eq_left hpH,union_insert] at hbad
  have hmiss : p ∉ S ∪ earlier H p := by
    intro h
    exact hbad (by rwa [insert_eq_of_mem h])
  refine ⟨p,hpH,S ∪ earlier H p,mem_powerset.mpr ?_,rfl,hprev,hbad,hbefore⟩
  intro q hq
  exact mem_erase.mpr ⟨fun h => hmiss (h ▸ hq),union_subset hS (filter_subset _ _) hq⟩

theorem factor_pos (hp : p.Prime) : 0 < (p : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast hp.one_lt)

theorem weight_pos (hH : ∀ q ∈ H, Nat.Prime q) (hs : S ⊆ H) : 0 < weight S :=
  prod_pos fun q hq => factor_pos (hH q (hs hq))

theorem volume_eq_rank (hH : ∀ q ∈ H, Nat.Prime q) (hF : F ⊆ H.powerset) :
    volume F = (rank F : ℝ) := by
  unfold volume weight rank
  rw [Nat.cast_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [Nat.cast_prod]
  refine prod_congr rfl fun q hq => ?_
  rw [Nat.cast_sub (hH q (mem_powerset.mp (hF hS) hq)).one_lt.le,Nat.cast_one]

theorem weight_ratio (hH : ∀ q ∈ H, Nat.Prime q) (hT : T ⊆ H) (hs : S ⊆ T) :
    weight S = weight T * ∏ q ∈ T \ S, ((q : ℝ) - 1)⁻¹ := by
  rw [prod_inv_distrib]
  change weight S = weight T * (weight (T \ S))⁻¹
  have he : weight (T \ S) * weight S = weight T := prod_sdiff hs
  have hd := weight_pos hH (sdiff_subset.trans hT : T \ S ⊆ H)
  rw [← he,mul_comm (weight (T \ S)),mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]

theorem euler_factor {q : ℕ} (hq : q.Prime) :
    (1 - (q : ℝ)⁻¹)⁻¹ = 1 + ((q : ℝ)-1)⁻¹ := by
  have h₁ := factor_pos hq
  have h₀ : (q : ℝ) ≠ 0 := by linarith
  rw [show (1 : ℝ) - (q : ℝ)⁻¹ = ((q : ℝ)-1) / q by field_simp]
  rw [inv_div]
  field_simp
  ring

theorem euler_expansion (hH : ∀ q ∈ H, Nat.Prime q) :
    euler H = ∑ U ∈ H.powerset, ∏ q ∈ U, ((q : ℝ) - 1)⁻¹ := by
  rw [← prod_one_add]
  exact prod_congr rfl fun q hq => euler_factor (hH q hq)

/-- This counts all possible starting vertices reaching T just before p,
including paths which may already have left and reentered the family. -/
theorem edge_load (hH : ∀ q ∈ H, Nat.Prime q) (hT : T ⊆ H) (F : Finset (Finset ℕ))
    (p : ℕ) :
    (∑ S ∈ F with S ∪ earlier H p = T, weight S) ≤ weight T * euler (earlier H p) := by
  let D := F.filter (fun S => S ∪ earlier H p = T)
  let removed := fun S => T \ S
  have hsub {S : Finset ℕ} (hs : S ∈ D) : S ⊆ T := by
    rw [← (mem_filter.mp hs).2]
    exact subset_union_left
  have him : D.image removed ⊆ (earlier H p).powerset := by
    intro U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    apply mem_powerset.mpr
    intro q hq
    obtain ⟨hqt,hqs⟩ := mem_sdiff.mp hq
    rw [← (mem_filter.mp hs).2] at hqt
    exact (mem_union.mp hqt).resolve_left hqs
  have hinj : Set.InjOn removed ↑D := by
    intro S hs U hu he
    exact (Finset.sdiff_sdiff_eq_self (hsub hs)).symm.trans
      ((congrArg (fun V => T \ V) he).trans (Finset.sdiff_sdiff_eq_self (hsub hu)))
  have hpr : ∀ q ∈ earlier H p, Nat.Prime q := fun q hq => hH q (mem_filter.mp hq).1
  rw [euler_expansion hpr,mul_sum]
  calc
    (∑ S ∈ D, weight S) =
        ∑ U ∈ D.image removed, weight T * ∏ q ∈ U, ((q : ℝ)-1)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl fun S hs => weight_ratio hH hT (hsub hs)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg him (fun U hu _ => ?_)
      exact mul_nonneg (weight_pos hH hT).le (prod_nonneg fun q hq =>
        (inv_pos.mpr (factor_pos (hpr q (mem_powerset.mp hu hq)))).le)

/-- The path contribution to a crossing, zero when the path misses the edge. -/
def charge (H : Finset ℕ) (F : Finset (Finset ℕ)) (S : Finset ℕ) (p : ℕ) (T : Finset ℕ) :
    ℝ := (if S ∪ earlier H p = T then weight S else 0) * jump F T p

theorem charge_nonneg (hH : ∀ q ∈ H, Nat.Prime q) (hS : S ⊆ H)
    (F : Finset (Finset ℕ)) (p : ℕ) (T : Finset ℕ) :
    0 ≤ charge H F S p T := by
  exact mul_nonneg (ite_nonneg (weight_pos hH hS).le le_rfl) (abs_nonneg _)

theorem vertex_charge (hH : ∀ q ∈ H, Nat.Prime q)
    (hS : S ⊆ H) (hin : S ∈ F) (hout : H ∉ F) :
    weight S ≤ ∑ p ∈ H, ∑ T ∈ (H.erase p).powerset, charge H F S p T := by
  obtain ⟨p,hp,T,hT,he,ht,hout',_⟩ := first_exit hS hin hout
  have hc : charge H F S p T = weight S := by simp [charge,he,jump,ht,hout']
  rw [← hc]
  exact (single_le_sum (f := charge H F S p) (fun U _ => charge_nonneg hH hS F p U) hT).trans
    (single_le_sum (f := fun q => ∑ U ∈ (H.erase q).powerset, charge H F S q U)
      (fun q _ => sum_nonneg fun U _ => charge_nonneg hH hS F q U) hp)

theorem edge_charge (hH : ∀ q ∈ H, Nat.Prime q) (hT : T ⊆ H) (F : Finset (Finset ℕ))
    (p : ℕ) :
    (∑ S ∈ F, charge H F S p T) ≤ euler (earlier H p) * (weight T * jump F T p) := by
  unfold charge
  rw [← sum_mul,← sum_filter,← mul_assoc,mul_comm (euler _)]
  exact mul_le_mul_of_nonneg_right (edge_load hH hT F p) (abs_nonneg _)

/-- Before using any analytic estimate, the exact Euler product controls
the congestion in each direction of the Boolean lattice. -/
theorem volume_le_weighted_jumps (hH : ∀ q ∈ H, Nat.Prime q)
    (hF : F ⊆ H.powerset) (hout : H ∉ F) :
    volume F ≤ ∑ p ∈ H, euler (earlier H p) *
      ∑ T ∈ (H.erase p).powerset, weight T * jump F T p := by
  calc
    volume F ≤ ∑ S ∈ F, ∑ p ∈ H, ∑ T ∈ (H.erase p).powerset, charge H F S p T :=
      sum_le_sum fun S hs => vertex_charge hH (mem_powerset.mp (hF hs)) hs hout
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun T ht => edge_charge hH
        ((mem_powerset.mp ht).trans (erase_subset _ _)) F p

/-- With the Mertens bound for the preceding factors, the determinant
boundary is at least L times the total rank. -/
theorem weighted_boundary (hH : ∀ q ∈ H, Nat.Prime q)
    (hF : F ⊆ H.powerset) (hout : H ∉ F)
    {L : ℝ} (hm : ∀ p ∈ H, L * euler (earlier H p) ≤ Real.log p) :
    L * volume F ≤ boundary H F := by
  have hsum (p : ℕ) : 0 ≤ ∑ T ∈ (H.erase p).powerset, weight T * jump F T p :=
    sum_nonneg fun T ht =>
      mul_nonneg (weight_pos hH ((mem_powerset.mp ht).trans (erase_subset _ _))).le
        (abs_nonneg _)
  rcases le_total L 0 with hL | hL
  · have hv : 0 ≤ volume F := sum_nonneg fun S hs =>
      (weight_pos hH (mem_powerset.mp (hF hs))).le
    refine (mul_nonpos_of_nonpos_of_nonneg hL hv).trans (sum_nonneg fun p hp => ?_)
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (hH p hp).one_lt.le)) (hsum p)
  refine (mul_le_mul_of_nonneg_left (volume_le_weighted_jumps hH hF hout) hL).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm p hp) (hsum p)

/-- All primes at most n. -/
def primesTo (n : ℕ) : Finset ℕ := (range (n+1)).filter Nat.Prime

theorem mem_primesTo {q n : ℕ} : q ∈ primesTo n ↔ q ≤ n ∧ q.Prime := by
  simp [primesTo]

theorem one_le_factor {q : ℕ} (hq : q.Prime) : 1 ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
  rw [euler_factor hq]
  exact le_add_of_nonneg_right (inv_pos.mpr (factor_pos hq)).le

theorem one_le_euler (hH : ∀ q ∈ H, Nat.Prime q) : 1 ≤ euler H :=
  Finset.one_le_prod₀ fun q hq => one_le_factor (hH q hq)

theorem euler_mono (hH : ∀ q ∈ H, Nat.Prime q) (hS : S ⊆ H) :
    euler S ≤ euler H :=
  prod_le_prod_of_subset_of_one_le₀ hS
    (fun q hq => zero_le_one.trans (one_le_factor (hH q (hS hq))))
    (fun q hq _ => one_le_factor (hH q hq))

/-- Missing prime directions only decrease the product. -/
theorem prefix_product {Y : ℕ} (hH : ∀ q ∈ H, Nat.Prime q)
    (hY : ∀ q ∈ H, Y < q) (hp : p ∈ H) :
    euler (earlier H p) * euler (primesTo Y) ≤ euler (primesTo p) := by
  have hd : Disjoint (earlier H p) (primesTo Y) := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact (hY q (mem_filter.mp hq).1).not_ge (mem_primesTo.mp hq').1
  have hs : earlier H p ∪ primesTo Y ⊆ primesTo p := by
    intro q hq
    apply mem_primesTo.mpr
    rcases mem_union.mp hq with h | h
    · exact ⟨(mem_filter.mp h).2.le,hH q (mem_filter.mp h).1⟩
    · exact ⟨(mem_primesTo.mp h).1.trans (hY p hp).le,(mem_primesTo.mp h).2⟩
  have he := euler_mono (fun q hq => (mem_primesTo.mp hq).2) hs
  unfold euler at he ⊢
  rwa [prod_union hd] at he

/-- A common additive error for the two complete Mertens products
costs at most twice that error in the logarithmic coefficient. -/
theorem mertens_prefix {Y : ℕ} {a C : ℝ} (hH : ∀ q ∈ H, Nat.Prime q)
    (hY : ∀ q ∈ H, Y < q) (hp : p ∈ H) (ha : 0 < a) (hc : 0 ≤ C)
    (hm : ∀ n : ℕ, Y ≤ n → |euler (primesTo n) - a * Real.log n| ≤ a*C) :
    (Real.log Y - 2*C) * euler (earlier H p) ≤ Real.log p := by
  have h₁ := (abs_le.mp (hm Y le_rfl)).1
  have h₂ := (abs_le.mp (hm p (hY p hp).le)).2
  have he : 1 ≤ euler (earlier H p) :=
    one_le_euler fun q hq => hH q (mem_filter.mp hq).1
  have he' : 0 ≤ euler (earlier H p) := zero_le_one.trans he
  have hlow : a * (Real.log Y - C) ≤ euler (primesTo Y) := by linarith
  have hbound : (Real.log Y - C) * euler (earlier H p) ≤ Real.log p + C := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = euler (earlier H p) * (a * (Real.log Y - C)) := by ring
      _ ≤ euler (earlier H p) * euler (primesTo Y) := mul_le_mul_of_nonneg_left hlow he'
      _ ≤ euler (primesTo p) := prefix_product hH hY hp
      _ ≤ _ := by linarith
  linarith [mul_le_mul_of_nonneg_left he hc]

/-- The logarithmic determinant identity gives the root covolume
bound with the main coefficient of log Y equal to one. -/
theorem root_covolume {D Y C : ℝ} (hH : ∀ q ∈ H, Nat.Prime q)
    (hF : F ⊆ H.powerset) (hout : H ∉ F)
    (hr : 0 < volume F) (hd : 0 < D) (hy : 0 < Y)
    (hm : ∀ p ∈ H, (Real.log Y - 2*C) * euler (earlier H p) ≤ Real.log p)
    (hdet : 2 * Real.log D = boundary H F) :
    Real.exp (-C) * Real.sqrt Y ≤ D ^ (1 / volume F) := by
  have hh := weighted_boundary hH hF hout hm
  rw [← hdet] at hh
  have hs := Real.sqrt_pos_of_pos hy
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hs) (Real.rpow_pos_of_pos hd _),
    Real.log_mul (Real.exp_pos _).ne' hs.ne',Real.log_exp,Real.log_sqrt hy.le,
    Real.log_rpow hd,div_mul_eq_mul_div,one_mul,le_div_iff₀ hr]
  linarith

/-- Mertens' estimate for complete initial prime products and the local
determinant identity imply the bound for arbitrary high prime sets. -/
theorem root_covolume_of_mertens {Y : ℕ} {D a C : ℝ}
    (hH : ∀ q ∈ H, Nat.Prime q) (hY : ∀ q ∈ H, Y < q)
    (hF : F ⊆ H.powerset) (hout : H ∉ F) (hr : 0 < rank F) (hd : 0 < D)
    (hy : 0 < Y) (ha : 0 < a) (hc : 0 ≤ C)
    (hm : ∀ n : ℕ, Y ≤ n → |euler (primesTo n) - a * Real.log n| ≤ a*C)
    (hdet : 2 * Real.log D = boundary H F) :
    Real.exp (-C) * Real.sqrt Y ≤ D ^ (1 / (rank F : ℝ)) := by
  have hv := volume_eq_rank hH hF
  rw [← hv]
  refine root_covolume hH hF hout ?_ hd (by exact_mod_cast hy)
    (fun _ hp => mertens_prefix hH hY hp ha hc hm) hdet
  rw [hv]
  exact_mod_cast hr

end
end Unity.Boundary
