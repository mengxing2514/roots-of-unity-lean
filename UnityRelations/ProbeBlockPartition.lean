module

public import UnityRelations.ProbeBlockDefs
public import UnityRelations.VariableMann

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

variable {s m : ℕ} {z : Fin s → ℂ} {c : Fin s → ℤ}

/-- A partition covers zero coefficients as well, by singleton packets. -/
private theorem partition (x : Fin s → ℂ) (U : Finset (Fin s)) (hz : ∑ i ∈ U, x i = 0) :
    ∃ B : Fin s → Finset (Fin s), ∀ i ∈ U, i ∈ B i ∧ B i ⊆ U ∧
      (∀ j ∈ B i, B j = B i) ∧ (∑ j ∈ B i, x j) = 0 ∧
      ∀ V ⊆ B i, V.Nonempty → V ≠ B i → (∑ j ∈ V, x j) ≠ 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U.Nonempty
    · let F := U.powerset.filter fun V => V.Nonempty ∧ (∑ i ∈ V, x i) = 0
      have hF : F.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hU, hz⟩⟩
      obtain ⟨V, hV, hmin⟩ := exists_min_image F card hF
      obtain ⟨hVU, hne, hzero⟩ := mem_filter.mp hV
      replace hVU := mem_powerset.mp hVU
      have hsub : U \ V ⊂ U := sdiff_ssubset hVU hne
      obtain ⟨B, hB⟩ := ih (U \ V) hsub (by rw [sum_sdiff_eq_sub hVU, hz, hzero, sub_zero])
      refine ⟨fun i => if i ∈ V then V else B i, fun i hi => ?_⟩
      by_cases h : i ∈ V
      · simp only [h, ite_true]
        refine ⟨trivial, hVU, fun j hj => ite_eq_left hj, hzero, fun T ht hn hne' htz => ?_⟩
        exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hne'⟩)).not_ge <|
          hmin T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hVU), hn, htz⟩)
      · obtain ⟨hs, hsubB, he, hzeroB, hminB⟩ := hB i (mem_sdiff.mpr ⟨hi,h⟩)
        simp only [h, ite_false]
        refine ⟨hs, hsubB.trans sdiff_subset, fun j hj => ?_, hzeroB, hminB⟩
        rw [ite_eq_right (mem_sdiff.mp (hsubB hj)).2, he j hj]
    · exact ⟨fun _ => ∅, fun i hi => (hU ⟨i,hi⟩).elim⟩

theorem nonzero (hm : Squarefree m) (hz : ∀ i, z i ^ m = 1) (i : Fin s) : z i ≠ 0 := by
  intro h
  have h1 := hz i
  rw [h, zero_pow hm.ne_zero] at h1
  exact zero_ne_one h1


theorem coprime (hm : Squarefree m) {p : ℕ} (hp : p ∈ m.primeFactors) :
    p.Coprime (m / p) :=
  Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1])

private theorem agree (hm : Squarefree m) (hz : ∀ i, z i ^ m = 1)
    {V : Finset (Fin s)} (hs : (∑ j ∈ V, (c j : ℂ) * z j) = 0)
    (hmin : ∀ u ⊆ V, u.Nonempty → u ≠ V → (∑ j ∈ u, (c j : ℂ) * z j) ≠ 0)
    {i j : Fin s} (hi : i ∈ V) (hj : j ∈ V) {p : ℕ} (hp : p ∈ m.primeFactors)
    (hsz : V.card < p) : proj p (m/p) (z i) = proj p (m/p) (z j) := by
  have hh (u : Finset (Fin s)) :
      (∑ l ∈ u, ((c l : ℚ) : ℂ) * (z l / z j)) = (∑ l ∈ u, (c l : ℂ) * z l) / z j := by
    simp only [sum_div, Rat.cast_intCast, mul_div_assoc]
  obtain ⟨d,hd,hdm,_,hbound,hpow⟩ := Variable.mann_divisor (b := fun i => (c i : ℚ))
    (z := fun l => z l / z j) (Nat.pos_of_ne_zero hm.ne_zero) hj (div_self (nonzero hm hz j))
    (fun l _ => by rw [div_pow, hz l, hz j, div_one]) (by rw [hh, hs, zero_div])
    (fun u hu hn hne => by rw [hh]; exact div_ne_zero (hmin u hu hn hne) (nonzero hm hz j))
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hcop : p.Coprime d := hpr.coprime_iff_not_dvd.mpr fun h =>
    hsz.not_ge (hbound p (Nat.mem_primeFactors.mpr ⟨hpr,h,hd.ne'⟩))
  have hdiv : d ∣ m / p := hcop.symm.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hpd])
  obtain ⟨k,hk⟩ := hdiv
  have e : (z i / z j) ^ (m / p) = 1 := by rw [hk, pow_mul, hpow i hi, one_pow]
  have h := proj_kill (coprime hm hp) e
  rw [proj_div] at h
  exact (div_eq_one_iff_eq (pow_ne_zero _ (nonzero hm hz j))).mp h

theorem exists_trial (hm : Squarefree m) (hz : ∀ i, z i ^ m = 1)
    (hs : (∑ j, (c j : ℂ) * z j) = 0) : Nonempty (Trial m z c) := by
  obtain ⟨B, hB⟩ := partition (fun i => (c i : ℂ) * z i) univ hs
  have b i := hB i (mem_univ i)
  have hn i : (B i).Nonempty := ⟨i, (b i).1⟩
  refine ⟨⟨B, fun i => (B i).min' (hn i), fun i => (b i).1, fun i => (b i).2.2.1,
    fun i => (b i).2.2.2.1, fun i => min'_mem _ _, ?_, fun i => (b i).2.2.2.2, ?_⟩⟩
  · intro i j hj
    simp only [(b i).2.2.1 j hj]
  · intro i j hj _ hp hsz
    exact agree hm hz (b i).2.2.2.1 (b i).2.2.2.2 (b i).1 hj hp hsz

end Unity.ProbeBlock
end
