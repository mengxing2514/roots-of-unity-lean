module

public import UnityRelations.PrimeProductsSeries
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# Selecting a squarefree order for a prescribed length

Chebyshev's lower bound for ψ and the lower order term ψ − θ suffice to
keep every selected prime below 2 log k. Bertrand's theorem allows the
removal of one factor so that the totient lies between k/12 and k/3.
-/

namespace Unity.RationalOrders

open Unity.PrimeProducts Real Filter Finset

noncomputable section

private theorem log_two_lb : (7 : ℝ) / 12 ≤ log 2 := by
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  have he : log ((3 : ℝ) / 4) + log ((2 : ℝ) / 3) = -log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      show (3 : ℝ) / 4 * (2 / 3) = 2⁻¹ by norm_num, Real.log_inv]
  linarith only [he, h₁, h₂]

theorem totient_growth :
    ∀ᶠ y : ℕ in atTop, 13 / 24 * (y : ℝ) ≤ log ((primorial y).totient : ℝ) := by
  have h₁ := Chebyshev.isLittleO_psi_sub_theta_id.bound
    (by norm_num : (0 : ℝ) < 1 / 100)
  have h₂ := Real.isLittleO_log_id_atTop.bound
    (by norm_num : (0 : ℝ) < 1 / 2000)
  filter_upwards [eventually_ge_atTop 2000, tendsto_natCast_atTop_atTop.eventually h₁,
    tendsto_natCast_atTop_atTop.eventually h₂] with y hy hc hl
  have hy' : (2000 : ℝ) ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_pos hy0] at hc hl
  have htheta : 7 / 12 * (y : ℝ) - (1 / 100) * y ≤ log (primorial y : ℝ) := by
    have hpsi := Chebyshev.psi_ge_of_seven_le (show 7 ≤ y by omega)
    have hdiff := (le_abs_self _).trans hc
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hdiff
    linarith only [hpsi, hdiff, mul_le_mul_of_nonneg_left log_two_lb hy0.le]
  have hp : ∀ p ∈ y.primesLE, Nat.Prime p := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hm := Unity.MergedAxes.mertens y (by omega)
  rw [← log_euler hp, euler_eq_totient hp, ← primorial_eq_prod_primesLE,
    Real.log_div (by exact_mod_cast (primorial_pos y).ne')
      (by exact_mod_cast (Nat.totient_pos.mpr (primorial_pos y)).ne')] at hm
  have hly : 0 < log (2 * y) := Real.log_pos (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 20 * log (2 * y) by positivity)
  rw [Real.log_mul (x := 2) (y := (y : ℝ)) (by norm_num) hy0.ne'] at hm hlog
  linarith only [htheta, hm, hlog, (le_abs_self _).trans hl, hy',
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem threshold :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ 2 * log k ∧
      k < 3 * (primorial p).totient ∧ 3 * (primorial p).totient ≤ k * (p - 1) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp totient_growth
  have hlim : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    hlim.eventually (eventually_ge_atTop ((M : ℝ) + 10))] with k hk hl
  change (M : ℝ) + 10 ≤ log k at hl
  let y := ⌊2 * log (k : ℝ)⌋₊
  have hy : M ≤ y := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hy' : 2 * log k < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : log (k : ℝ) < log ((primorial y).totient : ℝ) := by
    linarith only [hl, hy', hM y hy, Nat.cast_nonneg (α := ℝ) M]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb : k < (primorial y).totient := by
    exact_mod_cast (Real.log_lt_log_iff hk'
      (by exact_mod_cast Nat.totient_pos.mpr (primorial_pos y))).mp hlt
  have hex : ∃ z, k < 3 * (primorial z).totient := ⟨y, by omega⟩
  let z := Nat.find hex
  have hz : k < 3 * (primorial z).totient := Nat.find_spec hex
  have hz' : z ≤ y := Nat.find_min' hex (show k < 3 * (primorial y).totient by omega)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, primorial_zero, Nat.totient_one] at hz
    omega
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hz₀
  have hprev : 3 * (primorial p).totient ≤ k := le_of_not_gt (Nat.find_min hex
    (show p < z by omega))
  rw [hp] at hz hz'
  have hpr : Nat.Prime (p + 1) := by
    by_contra hr
    have he : primorial (p + 1) = primorial p := by
      rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, ite_eq_right hr,
        ← primorial_eq_prod_primesLE]
    rw [he] at hz
    omega
  refine ⟨p + 1, hpr, ?_, hz, ?_⟩
  · exact (Nat.le_floor_iff (by linarith [Nat.cast_nonneg (α := ℝ) M])).mp hz'
  · have hnm : p + 1 ∉ p.primesLE := by simp [Nat.mem_primesLE]
    have he : primorial (p + 1) = (p + 1) * primorial p := by
      rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, ite_eq_left hpr,
        Finset.prod_insert hnm, ← primorial_eq_prod_primesLE]
    have hcop : (p + 1).Coprime (primorial p) :=
      hpr.coprime_iff_not_dvd.mpr (fun h => (Nat.not_succ_le_self p)
        (hpr.dvd_primorial_iff.mp h))
    rw [he, Nat.totient_mul hcop, Nat.totient_prime hpr]
    exact (show 3 * ((p + 1 - 1) * (primorial p).totient) =
      3 * (primorial p).totient * (p + 1 - 1) by ring).le.trans (Nat.mul_le_mul_right _ hprev)

private theorem remove_one {p k : ℕ} (hp : p.Prime)
    (hlo : k < 3 * (primorial p).totient)
    (hhi : 3 * (primorial p).totient ≤ k * (p - 1)) :
    ∃ r ∈ p.primesLE, let m := ∏ a ∈ p.primesLE.erase r, a
      k ≤ 12 * m.totient ∧ 3 * m.totient ≤ k := by
  let F := (primorial p).totient
  have hex : ∃ z : ℕ, 3 * F ≤ k * z := ⟨p - 1, hhi⟩
  let u := Nat.find hex
  have hu : 3 * F ≤ k * u := Nat.find_spec hex
  have hpu : u ≤ p - 1 := Nat.find_min' hex hhi
  have hpos : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    unfold F at hu
    omega
  have hprev : k * (u - 1) < 3 * F :=
    lt_of_not_ge (Nat.find_min hex (show u - 1 < u by omega))
  have hu' : k * u ≤ 6 * F := by
    have he : k * u = k * (u - 1) + k := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    change k < 3 * F at hlo
    omega
  obtain ⟨b, hb, hbl, hbu⟩ := Nat.exists_prime_lt_and_le_two_mul u hpos
  let r := min p b
  have hr : Nat.Prime r := by
    unfold r
    rcases le_total p b with h | h
    · rw [min_eq_left h]; exact hp
    · rw [min_eq_right h]; exact hb
  have hrp : r ∈ p.primesLE := Nat.mem_primesLE.mpr ⟨min_le_left _ _, hr⟩
  have hru : u ≤ r - 1 := by unfold r; omega
  have hrb : r - 1 ≤ 2 * u := by unfold r; omega
  have hrpos : 0 < r - 1 := by omega
  let m := ∏ a ∈ p.primesLE.erase r, a
  have he : m.totient * (r - 1) = F := by
    have hpr : ∀ a ∈ p.primesLE, Nat.Prime a := fun _ ha => (Nat.mem_primesLE.mp ha).2
    unfold m F
    rw [primorial_eq_prod_primesLE, totient_prod hpr,
      totient_prod (fun a ha => hpr a (Finset.mem_erase.mp ha).2)]
    exact Finset.prod_erase_mul _ (fun a : ℕ => a - 1) hrp
  refine ⟨r, hrp, ?_, ?_⟩
  · change k ≤ 12 * m.totient
    apply Nat.le_of_mul_le_mul_right _ hrpos
    rw [mul_assoc, he]
    refine (Nat.mul_le_mul_left k hrb).trans ?_
    rw [show k * (2 * u) = 2 * (k * u) by ring]
    omega
  · change 3 * m.totient ≤ k
    apply Nat.le_of_mul_le_mul_right _ hrpos
    rw [mul_assoc, he]
    exact hu.trans (Nat.mul_le_mul_left _ hru)

/-- The order before singling out its largest prime. -/
theorem chosen_orders :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ (p : ℝ) ≤ 2 * log k) ∧
      2 < euler S ∧
      let m := ∏ p ∈ S, p
      k ≤ 12 * m.totient ∧ 3 * m.totient ≤ k ∧ 2 * k ≤ m ∧
      (k : ℝ) * log (log k) / 96 ≤ m ∧
      (m : ℝ) ≤ 40 * Real.exp 1 * k * log (log k) := by
  have hlim : Tendsto (fun k : ℕ => Real.log (Real.log k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [threshold, eventually_ge_atTop 3,
    hlim.eventually (eventually_ge_atTop 200)] with k hth hk hl
  change (200 : ℝ) ≤ log (log k) at hl
  obtain ⟨p, hp, hpk, hlo, hhi⟩ := hth
  obtain ⟨r, _, h1, h2⟩ := remove_one hp hlo hhi
  let S := p.primesLE.erase r
  let m := ∏ p ∈ S, p
  have hpr (b) (hb : b ∈ S) : Nat.Prime b ∧ (b : ℝ) ≤ 2 * log k := by
    obtain ⟨hle, hprim⟩ := Nat.mem_primesLE.mp (Finset.mem_erase.mp hb).2
    exact ⟨hprim, (show (b : ℝ) ≤ p by exact_mod_cast hle).trans hpk⟩
  have hs : ∀ b ∈ S, Nat.Prime b := fun b hb => (hpr b hb).1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hk1 : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk := Real.log_pos hk1
  have h4 : log 4 ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hkp : log (k : ℝ) ≤ 4 * p := by
    have hb : (k : ℝ) ≤ 3 * primorial p := by
      exact_mod_cast hlo.le.trans (Nat.mul_le_mul_left 3 (Nat.totient_le _))
    have hlog := Real.log_le_log (by linarith) hb
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (primorial_pos p).ne')] at hlog
    have hθ : log (primorial p : ℝ) ≤ log 4 * p := prime_prod_log_le (N := p) (by rfl)
    linarith only [hlog, hθ, hp2, mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg p),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hp_lo : log (log k) ≤ 2 * log p := by
    have h := Real.log_le_log hlogk hkp
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    linarith only [h, h4, hl]
  have hp_hi : log (2 * (p : ℝ)) ≤ 2 * log (log k) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < 2 * p)
      (by linarith : (2 : ℝ) * p ≤ 4 * log k)
    rw [Real.log_mul (x := 4) (y := log k) (by norm_num) hlogk.ne'] at h
    linarith only [h, h4, hl]
  have heq : euler S = (m : ℝ) / m.totient := euler_eq_totient hs
  have hel : log (log k) / 8 ≤ euler S := by
    rw [heq]
    have hed : log (p : ℝ) / 4 ≤ (m : ℝ) / m.totient :=
      (erased_prime_bounds hp.two_le r).1
    linarith only [hp_lo, hed]
  have heh : euler S ≤ 40 * Real.exp 1 * log (log k) := by
    have hupper := rho_upper Set.univ (x := (p : ℝ)) (by linarith)
    change euler (primeSet Set.univ (p : ℝ)) ≤ _ at hupper
    rw [primeSet_univ, Nat.floor_natCast] at hupper
    refine (euler_mono (fun _ hp => (Nat.mem_primesLE.mp hp).2) (Finset.erase_subset r _)).trans ?_
    linarith only [hupper, mul_le_mul_of_nonneg_left hp_hi (Real.exp_pos 1).le]
  have hf : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (prime_prod_pos hs)
  have h1' : (k : ℝ) ≤ 12 * m.totient := by exact_mod_cast h1
  have h2' : 3 * (m.totient : ℝ) ≤ k := by exact_mod_cast h2
  refine ⟨S, hpr, by linarith only [hel, hl], h1, h2, ?_, ?_, ?_⟩
  · have h24 : 24 ≤ (m : ℝ) / m.totient := by linarith only [heq, hel, hl]
    have hroom : (2 : ℝ) * k ≤ m := by linarith only [h1', (le_div_iff₀ hf).mp h24]
    exact_mod_cast hroom
  · rw [heq] at hel
    linarith only [(le_div_iff₀ hf).mp hel,
      mul_le_mul_of_nonneg_right h1' (show 0 ≤ log (log k) by linarith only [hl])]
  · rw [heq] at heh
    linarith only [(div_le_iff₀ hf).mp heh, mul_le_mul_of_nonneg_left
      (show (m.totient : ℝ) ≤ k by linarith only [hf,h2'])
      (show 0 ≤ 40 * Real.exp 1 * log (log k) by
        have : 0 ≤ log (log k) := by linarith only [hl]
        positivity)]

end

end Unity.RationalOrders
