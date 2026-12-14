module

public import UnityRelations.RoughConnected
public import UnityRelations.RoughSplitDefs
public import UnityRelations.VariableDefs

/-!
Pass from a normalized minimal relation, including repeated entries, to
a connected set on the primes actually used. Projection to a subset of
these primes factors through the first projection.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughSupport
open Finset Unity.RoughConnected Unity.RoughSplit Unity.Variable
open scoped Classical

variable {Q P : Finset ℕ} {S : Finset ℂ}

theorem modulus_erase (hp : ∀ p ∈ Q, p.Prime) {p : ℕ} (h : p ∈ Q) :
    modulus Q / p = modulus (Q.erase p) := by
  have hq : p * modulus (Q.erase p) = modulus Q := mul_prod_erase Q (fun p => p) h
  rw [← hq, Nat.mul_div_cancel_left _ (hp p h).pos]

theorem exists_valid (hp : ∀ p ∈ Q, p.Prime) (h1 : 1 ∈ S) (hS : Connected S)
    (hz : ∀ z ∈ S, z ^ modulus Q = 1) : ∃ P ⊆ Q, Valid P S := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases h : ∀ p ∈ Q, ∃ z ∈ S, z ^ (modulus Q / p) ≠ 1
    · exact ⟨Q, Subset.refl _, hp, h1, hS, hz, h⟩
    push Not at h
    obtain ⟨p, hq, h⟩ := h
    rw [modulus_erase hp hq] at h
    obtain ⟨P, hP, hv⟩ := ih (Q.erase p) (erase_ssubset hq)
      (fun q hq' => hp _ (mem_of_mem_erase hq')) h
    exact ⟨P, hP.trans (erase_subset _ _), hv⟩

/-- The actual prime support lies in every other set of primes
whose product is a common exponent. -/
theorem valid_least (hv : Valid P S) (hp : ∀ p ∈ Q, p.Prime)
    (hz : ∀ z ∈ S, z ^ modulus Q = 1) : P ⊆ Q := by
  intro p h
  obtain ⟨z, hzs, hne⟩ := hv.used p h
  let _ : Fact p.Prime := ⟨hv.prime p h⟩
  have hd : p ∣ modulus P := Finset.dvd_prod_of_mem (fun i => i) h
  have he : (z ^ (modulus P / p)) ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd, hv.root z hzs]
  have ht := orderOf_eq_prime he hne
  have hq : (z ^ (modulus P / p)) ^ modulus Q = 1 := by
    rw [pow_right_comm, hz z hzs, one_pow]
  have hdiv : p ∣ modulus Q := ht ▸ orderOf_dvd_of_pow_eq_one hq
  have hpos : 0 < modulus Q := Finset.prod_pos (fun q hq => (hp q hq).pos)
  have hmem := (hv.prime p h).mem_primeFactors hdiv hpos.ne'
  simpa only [modulus, Nat.primeFactors_prod hp] using hmem

theorem valid_empty (h : Valid ∅ S) : S = {1} := by
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    simpa [modulus] using h.root z hz
  · rintro rfl
    exact h.one

theorem proj_comp {n2 n1 d : ℕ} (h21 : n2.Coprime n1) (hd : (n2 * n1).Coprime d)
    {z : ℂ} (hz : z ^ ((n2 * n1) * d) = 1) :
    proj n2 n1 (proj (n2 * n1) d z) = proj n2 (n1 * d) z := by
  let x := proj (n2 * n1) d z
  let y := proj d (n2 * n1) z
  have hx : x ^ (n2 * n1) = 1 := proj_pow hd hz
  have hy : y ^ d = 1 := proj_pow_right hd hz
  have hc : n2.Coprime (n1 * d) := h21.mul_right (Nat.coprime_mul_iff_left.mp hd).1
  have h1 : (proj n1 n2 x * y) ^ (n1 * d) = 1 := by
    rw [mul_pow, pow_mul, proj_pow_right h21 hx, one_pow, pow_mul' y, hy, one_pow, mul_one]
  calc
    _ = proj n2 (n1 * d) (proj n2 n1 x * (proj n1 n2 x * y)) :=
      (proj_of_mul hc (proj_pow h21 hx) h1).symm
    _ = _ := by rw [← mul_assoc, proj_mul_proj h21 hx, show x * y = z from proj_mul_proj hd hz]

variable {n d k : ℕ} {z : Fin k → ℂ} {b : Fin k → ℚ}

/-- A cut of the distinct support pulls back to a cut of the positions.
This retains all multiplicities without adding equal coefficients first. -/
theorem connected_support (hk : 0 < k) (hm : Minimal (fun i => (b i : ℂ) * z i)) :
    Connected (univ.image z) := by
  apply connected_of_noCut ⟨z ⟨0, hk⟩, mem_image_of_mem z (mem_univ _)⟩
  intro T ht hnt L hL
  let I := univ.filter fun i => z i ∈ T
  have hi : I.Nonempty := by
    obtain ⟨x, hx⟩ := hnt
    obtain ⟨i, _, rfl⟩ := mem_image.mp (ht hx)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have he : I = univ := by
    by_contra hne
    apply hm.2 I hi hne
    have hs := congrArg L hm.1
    simp only [← Rat.smul_def, map_sum, map_smul, map_zero] at hs
    unfold I
    rw [sum_filter]
    apply Eq.trans _ hs
    apply sum_congr rfl
    intro i _
    rw [hL _ (mem_image_of_mem z (mem_univ i)), smul_ite, smul_zero, Rat.smul_def]
  apply Finset.Subset.antisymm ht
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (show i ∈ I from he.symm ▸ mem_univ _)).2

theorem of_minimal (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d) (hk : 0 < k)
    (hz : ∀ i, z i ^ (n * d) = 1) (hnorm : Normalized z)
    (hmin : Minimal (fun i => (b i : ℂ) * z i)) :
    1 ∈ (univ.image fun i => proj n d (z i)) ∧
      Connected (univ.image fun i => proj n d (z i)) := by
  constructor
  · let j : Fin k := ⟨k - 1, by omega⟩
    refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
    rw [hnorm j (show k - 1 + 1 = k by omega), proj_one]
  · have hr : ∀ x ∈ univ.image z, x ^ (n * d) = 1 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hz i
    have h := Connected.image_proj hn hd hc hr (connected_support hk hmin)
    rw [Finset.image_image] at h
    exact h

theorem valid_of_minimal (hp : ∀ p ∈ Q, p.Prime) (hn : 0 < modulus Q) (hd : 0 < d)
    (hc : (modulus Q).Coprime d) (hk : 0 < k)
    (hz : ∀ i, z i ^ (modulus Q * d) = 1) (hnorm : Normalized z)
    (hmin : Minimal (fun i => (b i : ℂ) * z i)) :
    ∃ P ⊆ Q, Valid P (univ.image fun i => proj (modulus Q) d (z i)) := by
  obtain ⟨h1, hS⟩ := of_minimal hn hd hc hk hz hnorm hmin
  apply exists_valid hp h1 hS
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact proj_pow hc (hz i)

end Unity.RoughSupport
