import UniformCount.DenseDefs
import UniformCount.DenseLiftRoots
import UniformCount.DensePrime
import UniformCount.DenseMeasure
import UniformCount.DenseExtract

noncomputable section
namespace UniformCount.Dense
open Finset Unity.CyclotomicSlice
open scoped Classical

/-- Choose a finite enumeration using the known cardinality of the root set. -/
private abbrev rootEnumeration (n : ℕ) (hn : 0 < n) : Fintype (R n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < Nat.card (R n) := by rw [grid_natCard]; exact hn
  have : Finite (R n) := (Nat.card_pos_iff.mp hp).2
  exact Fintype.ofFinite _

/-- The one-element group has no nonzero integral relation.  A single
unit vector detects every nonzero coefficient. -/
theorem sensors_one (F : Fintype (R 1)) :
    @HasSensors (R 1) F (fun z : R 1 => z.val) 0 1 := by
  let r : R 1 := ⟨1, by simp⟩
  have he (z : R 1) : z = r := by
    apply Subtype.ext
    simpa only [pow_one] using z.property
  have hu : (univ : Finset (R 1)) = {r} := by
    ext z
    exact iff_of_true (mem_univ _) (mem_singleton.mpr (he z))
  have hz (x : R 1 → ℤ) : evalZ (fun z : R 1 => z.val) x = 0 ↔ x r = 0 := by
    simp [evalZ, hu, r]
  refine ⟨Empty, Unit, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 1, ?_, ?_, ?_, ?_⟩
  · intro x hx hne
    exfalso
    apply hne
    funext z
    rw [he z]
    exact (hz x).mp hx
  · constructor
    · intro x hx j
      simp [readZ, hu, (hz x).mp hx]
    · intro x hx
      refine ⟨(), ?_⟩
      have h1 := Int.one_le_abs (mt (hz x).mpr hx)
      simp only [readZ, hu, sum_singleton, mul_one]
      exact_mod_cast h1
  · simp
  · simp [length, hu]

theorem debt_insert_max {p : ℕ} {S : Finset ℕ} (hm : ∀ q ∈ S, q < p) :
    debt (insert p S) = debt S + (∏ q ∈ S, gain q) / ((p : ℝ) * Real.sqrt p) := by
  have hp : p ∉ S := fun h => (lt_irrefl p) (hm p h)
  have hf : (insert p S).filter (· < p) = S := by
    rw [filter_insert, ite_eq_right (lt_irrefl p)]
    exact filter_true_of_mem hm
  unfold debt
  rw [sum_insert hp, hf, add_comm]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro q hq
  rw [filter_insert, ite_eq_right (not_lt.mpr (hm q hq).le)]

theorem debt_mul_insert_max (n : ℕ) {p : ℕ} {S : Finset ℕ}
    (hp : 0 < p) (hm : ∀ q ∈ S, q < p) :
    ((n * p : ℕ) : ℝ) * debt (insert p S) =
    (p : ℝ) * (n * debt S) + (n * ∏ q ∈ S, gain q) / Real.sqrt p := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hr : Real.sqrt (p : ℝ) ≠ 0 := by positivity
  rw [debt_insert_max hm, Nat.cast_mul]
  field_simp

private theorem gain_mul_insert (n : ℕ) {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    ((n * p : ℕ) : ℝ) * (∏ q ∈ insert p S, gain q) =
    (p : ℝ) * gain p * (n * ∏ q ∈ S, gain q) := by
  rw [prod_insert hp, Nat.cast_mul]
  ring

private def sensorsAt (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ F : Fintype (R n), @HasSensors (R n) F (fun z => z.val)
    (n * debt S) (n * ∏ p ∈ S, gain p)

variable (step : ∀ (n p : ℕ) [Fintype (R n)] [Fintype (R (n * p))],
  0 < n → p.Prime → (¬ p ∣ n) → ∀ (s t : ℝ),
  HasSensors (fun z : R n => z.val) s t →
  HasSensors (fun z : R (n * p) => z.val) (p * s + t / Real.sqrt p) (p * gain p * t))

include step

private theorem product_sensors (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ cutoff < p) :
    sensorsAt (∏ p ∈ S, p) S := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [prod_empty]
    let _ := rootEnumeration 1 Nat.one_pos
    refine ⟨inferInstance, ?_⟩
    simpa [debt] using sensors_one (rootEnumeration 1 Nat.one_pos)
  | insert p S hm ih =>
    have hp := (h p (mem_insert_self _ _)).1
    have hs : ∀ q ∈ S, q.Prime ∧ cutoff < q := fun q hq => h q (mem_insert_of_mem hq)
    have hpS : p ∉ S := fun hq => (lt_irrefl p) (hm p hq)
    let n := ∏ q ∈ S, q
    have hn : 0 < n := Finset.prod_pos fun q hq => (hs q hq).1.pos
    have hcop : p.Coprime n :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq).1).mpr (hm q hq).ne'
    have hnd : ¬ p ∣ n := hp.coprime_iff_not_dvd.mp hcop
    obtain ⟨F, hF⟩ := ih hs
    rw [prod_insert hpS, Nat.mul_comm p]
    let _ := rootEnumeration (n * p) (Nat.mul_pos hn hp.pos)
    refine ⟨inferInstance, ?_⟩
    rw [debt_mul_insert_max n hp.pos hm, gain_mul_insert n hpS]
    exact step n p hn hp hnd _ _ hF

/-- Large distinct prime factors admit a dissociated subset with density at least 1/32. -/
theorem dense_products_32 (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ cutoff < p) :
    DenseAt (∏ p ∈ S, p) 32 := by
  let n := ∏ p ∈ S, p
  have hn : 0 < n := Finset.prod_pos fun p hp => (h p hp).1.pos
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨F, A, B, fA, fB, b, c, hsep, _, hb, _⟩ := product_sensors step S h
  have hlen : (∑ a, length (b a)) ≤ (Fintype.card (R n) : ℝ) / 1024 := by
    rw [grid_card]
    refine hb.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (debt_le S h) (by positivity)
  have hh := large_entropy (fun z : R n => z.val) b hsep hlen
  obtain ⟨D, hD, hi⟩ := extract_dense_32 _ hh
  rw [grid_card] at hD
  exact ⟨D, hD, hi⟩

theorem dense_products (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ cutoff < p) :
    DenseAt (∏ p ∈ S, p) (2 ^ 12) := by
  obtain ⟨D, hD, hi⟩ := dense_products_32 step S h
  exact ⟨D, hD.trans (Nat.mul_le_mul_left D.card (by norm_num)), hi⟩

end UniformCount.Dense
