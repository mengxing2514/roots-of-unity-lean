module

public import UnityRelations.PrimeProductsBasic

@[expose] public section

/-!
# Uniform bounds for prime products

The lower bound uses only a finite harmonic sum. For the comparison between
two cutoffs, removing primes can only decrease the intervening product.
-/

namespace Unity.PrimeProducts

open Finset Real
open scoped Classical

noncomputable section

variable {s : Finset ℕ} {x y : ℝ}

private def smooth (N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n.primeFactors ⊆ s)

private theorem smooth_sum (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ n ∈ smooth N s, (n : ℝ)⁻¹) ≤ euler s := by
  induction s using Finset.induction_on with
  | empty =>
    have hsub : smooth N ∅ ⊆ ({1} : Finset ℕ) := by
      intro n hn
      obtain ⟨hint, hfac⟩ := Finset.mem_filter.mp hn
      apply Finset.mem_singleton.mpr
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      have hn0 : 0 < n := (Finset.mem_Icc.mp hint).1
      exact Finset.notMem_empty p (hfac (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0.ne'⟩))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simp [euler]
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let T := smooth N (insert p s)
    let D := T.filter (p ∣ ·)
    have hu : T.filter (fun n => ¬p ∣ n) ⊆ smooth N s := by
      intro n hn
      obtain ⟨hm, hnd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hN, hfac⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨hN, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp (hfac hq) with rfl | hq'
      · exact (hnd (Nat.mem_primeFactors.mp hq).2.1).elim
      · exact hq'
    have hndsum := (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun n : ℕ => (n : ℝ)⁻¹) hu (fun _ _ _ => by positivity)).trans (ih hs')
    have hinj : Set.InjOn (fun n => n / p) (↑D : Set ℕ) := by
      intro m hm n hn he
      exact (Nat.div_mul_cancel (Finset.mem_filter.mp hm).2).symm.trans
        ((congrArg (fun u => u * p) he).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hn).2))
    have himg : D.image (fun n => n / p) ⊆ T := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hmT, hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hN, hfac⟩ := Finset.mem_filter.mp hmT
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hN
      have hi := Nat.div_pos (Nat.le_of_dvd hm1 hd) hp.pos
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hi, (Nat.div_le_self _ _).trans hmN⟩,
        (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)).trans hfac⟩
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hd : (p : ℝ) * ∑ n ∈ D, (n : ℝ)⁻¹ ≤ ∑ n ∈ T, (n : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum_of_injOn (fun n => n / p) hinj himg
      · intro n hn
        rw [Nat.cast_div (Finset.mem_filter.mp hn).2 (by linarith : (p : ℝ) ≠ 0),
          inv_div, div_eq_mul_inv]
      · intro n _ _
        positivity
    have hsplit : (∑ n ∈ D, (n : ℝ)⁻¹) + (∑ n ∈ T with ¬p ∣ n, (n : ℝ)⁻¹) =
        ∑ n ∈ T, (n : ℝ)⁻¹ :=
      Finset.sum_filter_add_sum_filter_not T (p ∣ ·) _
    have he : euler (insert p s) = (p : ℝ) / (p - 1) * euler s := Finset.prod_insert hps
    rw [he, div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < p - 1)]
    linarith only [hd, congrArg (fun z => (p : ℝ) * z) hsplit,
      mul_le_mul_of_nonneg_left hndsum (Nat.cast_nonneg p)]

private theorem log_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := Real.log_le_sub_one_of_pos
      (by positivity : 0 < ((N : ℝ) + 1 + 1) / (N + 1))
    rw [Real.log_div (by positivity) (by positivity)] at h
    have he : ((N : ℝ) + 1 + 1) / (N + 1) - 1 = (N + 1 : ℝ)⁻¹ := by
      field_simp
      ring
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith only [h, he, ih]

theorem rho_lower (hx : 1 ≤ x) :
    Real.log (2 * x) / 2 ≤ rho Set.univ x := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub : Icc 1 N ⊆ smooth N N.primesLE := by
    intro n hn
    refine Finset.mem_filter.mpr ⟨hn, ?_⟩
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn1 hd).trans hnN, hp'⟩
  have hprod : rho Set.univ x = euler N.primesLE := by
    change euler (primeSet Set.univ x) = _
    rw [primeSet_univ]
  rw [hprod]
  refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun n : ℕ => (n : ℝ)⁻¹) hsub (fun _ _ _ => by positivity)).trans
    (smooth_sum _ (fun _ hp => (Nat.mem_primesLE.mp hp).2)))
  have hx' : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlt : 2 * x ≤ ((N : ℝ) + 1)^2 := by nlinarith
  have hlog := Real.log_le_log (by linarith) hlt
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith only [hlog, log_le_harmonic N]

theorem euler_erase (r : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    euler s ≤ 2 * euler (s.erase r) := by
  by_cases hr : r ∈ s
  · have he : (r : ℝ) / (r - 1) * euler (s.erase r) = euler s :=
      Finset.mul_prod_erase s (fun p => (p : ℝ) / (p - 1)) hr
    exact he.symm.le.trans (mul_le_mul_of_nonneg_right (factor_bounds (hs r hr)).2
      (zero_le_one.trans (one_le_euler fun p hp => hs p (Finset.mem_erase.mp hp).2)))
  · rw [Finset.erase_eq_of_notMem hr]
    linarith only [one_le_euler hs]

theorem erased_prime_bounds {y : ℕ} (hy : 2 ≤ y) (r : ℕ) :
    let m := ∏ p ∈ y.primesLE.erase r, p
    Real.log (y : ℝ) / 4 ≤ (m : ℝ) / m.totient ∧
      Real.log (m : ℝ) ≤ Real.log 4 * y := by
  have hp : ∀ p ∈ y.primesLE, Nat.Prime p := fun _ h => (Nat.mem_primesLE.mp h).2
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hr := rho_lower (x := (y : ℝ)) (by linarith)
  change _ ≤ euler (primeSet Set.univ (y : ℝ)) at hr
  rw [primeSet_univ, Nat.floor_natCast] at hr
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < y) (by linarith : (y : ℝ) ≤ 2*y)
  refine ⟨?_, prime_prod_log_le (Finset.erase_subset _ _)⟩
  rw [← euler_eq_totient (s := y.primesLE.erase r) (fun p h => hp p (Finset.mem_erase.mp h).2)]
  linarith only [hr, hlog, euler_erase r hp]

theorem rho_interval (P : Set ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    rho P y ≤ 40 * Real.exp 1 * (Real.log (2 * y) / Real.log (2 * x)) * rho P x := by
  let D := primeSet P y \ primeSet P x
  let T := primeSet Set.univ y \ primeSet Set.univ x
  have h : D ⊆ T := by
    intro p hp
    obtain ⟨hpY, hpX⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr, hP, hle⟩ := mem_primeSet.mp hpY
    exact Finset.mem_sdiff.mpr ⟨mem_primeSet.mpr ⟨hpr, trivial, hle⟩,
      fun h' => hpX (mem_primeSet.mpr ⟨hpr, hP, (mem_primeSet.mp h').2.2⟩)⟩
  have hT := fun p (hp : p ∈ T) => primeSet_primes Set.univ y p (Finset.mem_sdiff.mp hp).1
  have hTx : euler T * rho Set.univ x = rho Set.univ y :=
    Finset.prod_sdiff (primeSet_mono (Set.Subset.refl _) hxy)
  have hDx : euler D * rho P x = rho P y :=
    Finset.prod_sdiff (primeSet_mono (Set.Subset.refl _) hxy)
  rw [← hDx]
  apply mul_le_mul_of_nonneg_right _ (rho_pos P x).le
  refine (euler_mono hT h).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos (by linarith : 1 < 2*x))]
  have hmul := mul_le_mul_of_nonneg_left (rho_lower hx)
    (zero_le_one.trans (one_le_euler hT))
  rw [hTx] at hmul
  linarith only [hmul, rho_upper Set.univ (hx.trans hxy)]

end

end Unity.PrimeProducts
