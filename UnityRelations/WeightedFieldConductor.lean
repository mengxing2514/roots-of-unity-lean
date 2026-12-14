module

public import UnityRelations.WeightedFieldRows

/-! Remove repeated primes and absorb the conductor into the finite type set. -/

@[expose] public section
noncomputable section
namespace Unity.WeightedField

open Unity.FieldAxes Unity.CyclotomicSlice Unity.RootColour Unity.Words
open scoped Classical

/-- The cyclotomic extension for the primes outside the conductor remains
disjoint from the field obtained by adjoining the conductor roots. -/
theorem conductor_disjoint {E : IntermediateField ℚ ℂ} {c m : ℕ}
    (hc : 0 < c) (hm : 0 < m) (hcop : c.Coprime m)
    (hE : E ⊓ F (c * m) ≤ F c) : K E c ⊓ F m = ⊥ := by
  have hz := Complex.isPrimitiveRoot_exp m hm.ne'
  have hd : degree (K E c) m = m.totient := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hc)
    rw [degree_eq_minpoly _ hm hz,
      relative_degree hE hc hm (dvd_refl c) (by rw [hcop.lcm_eq_mul]) hz,
      hcop.lcm_eq_mul, Nat.totient_mul hcop]
  have ht := conductor_degree (E := K E c) (c := m) (M := m) inf_le_right hm
    (dvd_refl m) (dvd_refl m)
  rw [hd] at ht
  exact IntermediateField.finrank_eq_one_iff.mp
    (Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hm) (ht.trans (one_mul _).symm))

theorem fresh_conductor {E : IntermediateField ℚ ℂ} {c m : ℕ}
    (hc : 0 < c) (hm : 0 < m) (hcop : c.Coprime m)
    (hE : E ⊓ F (c * m) ≤ F c) : Fresh (K E c) m := by
  have H : K E c ⊓ F m ≤ F 1 := by
    rw [conductor_disjoint hc hm hcop hE]
    exact bot_le
  intro n p hn hp hM h S y hy
  exact FieldAxes.sum_coprime S H hn hp (one_dvd _) hM h y hy

private theorem digit_choice {c m : ℕ} (hc : 0 < c) (hcop : c.Coprime m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ c) :
    ∃ j : ℂ → Fin c, ∀ z : ℂ, z ^ (c * m) = 1 → (z / ζ ^ (j z).val) ^ m = 1 := by
  let _ : NeZero c := ⟨hc.ne'⟩
  have h (z : ℂ) : ∃ i : Fin c, z ^ (c * m) = 1 → (z / ζ ^ i.val) ^ m = 1 := by
    by_cases hz : z ^ (c * m) = 1
    · have hzm : (z ^ m) ^ c = 1 := by rw [← pow_mul, Nat.mul_comm, hz]
      obtain ⟨i, hi, he⟩ := (hζ.pow_of_coprime m hcop.symm).eq_pow_of_pow_eq_one hzm
      refine ⟨⟨i, hi⟩, fun _ => ?_⟩
      change (z / ζ ^ i) ^ m = 1
      rw [div_pow, pow_right_comm ζ, ← he, div_self (pow_ne_zero _ (pow_ne_zero _
        (hζ.ne_zero hc.ne')))]
    · exact ⟨⟨0, hc⟩, fun hz' => (hz hz').elim⟩
  exact ⟨fun z => (h z).choose, fun z => (h z).choose_spec⟩

/-- Absorb the conductor digit into the label. Its weight is now shared among
the `c` possible digits. This step does not identify opposite roots. -/
theorem OddModel.coprime {C c m : ℕ} (hmodel : OddModel C)
    {E : IntermediateField ℚ ℂ} (hE : E ⊓ F (c * m) ≤ F c)
    (hc : 0 < c) (he : Even c) (hm : 0 < m) (hcop : c.Coprime m)
    (hsq : Squarefree m) {ι : Type} [Fintype ι] [Nonempty ι]
    {a : ι → ℂ} (ha : ∀ i, a i ∈ E) (ha0 : ∀ i, a i ≠ 0) :
    Bound (c * m) a ((C : ℝ) * c * Fintype.card ι)⁻¹ := by
  let _ : NeZero c := ⟨hc.ne'⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (c : ℂ))
  have hζ : IsPrimitiveRoot ζ c := Complex.isPrimitiveRoot_exp c hc.ne'
  have hz0 := hζ.ne_zero hc.ne'
  obtain ⟨j, hj⟩ := digit_choice hc hcop hζ
  let b (x : ι × Fin c) := a x.1 * ζ ^ x.2.val
  let encode (x : ι × ℂ) : (ι × Fin c) × ℂ := ((x.1, j x.2), x.2 / ζ ^ (j x.2).val)
  let decode (x : (ι × Fin c) × ℂ) : ι × ℂ := (x.1.1, ζ ^ x.1.2.val * x.2)
  have hi : Function.LeftInverse decode encode := by
    intro x
    change (x.1, ζ ^ (j x.2).val * (x.2 / ζ ^ (j x.2).val)) = x
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hz0)]
  have hvalues (s : Word ι) : values b (s.map encode) = values a s := by
    unfold values
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    change (a x.1 * ζ ^ (j x.2).val) * (x.2 / ζ ^ (j x.2).val) = a x.1 * x.2
    rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hz0)]
  have hmem (x : ι × Fin c) : b x ∈ K E c :=
    (K E c).mul_mem (le_K E c (ha _))
      (pow_mem (F_le_K E c (mem_F hζ.pow_eq_one)) x.2.val)
  have hne (x : ι × Fin c) : b x ≠ 0 := mul_ne_zero (ha0 _) (pow_ne_zero _ hz0)
  have hodd := Nat.coprime_two_left.mp (hcop.of_dvd_left (even_iff_two_dvd.mp he))
  have hb := hmodel (K E c) m hm hodd hsq (fresh_conductor hc hm hcop hE)
    (ι × Fin c) b hmem hne
  intro β A hA
  have hg : ∀ u ∈ A.image (Multiset.map encode), Good m b β u := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs0, hs1, hs2⟩ := hA s hs
    unfold Good
    rw [hvalues]
    refine ⟨?_, hs1, hs2⟩
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hq
    exact hj _ (hs0 x hx)
  have hbound := hb β _ hg
  rw [Finset.sum_image (Multiset.map_injective hi.injective).injOn] at hbound
  simpa only [Multiset.card_map, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hbound

private theorem repeated_factor {c m : ℕ} (h : ¬ (c.Coprime m ∧ Squarefree m)) :
    ∃ p t : ℕ, p.Prime ∧ m = t * p ∧ p ∣ c * t := by
  by_contra he
  apply h
  constructor
  · by_contra hcop
    obtain ⟨p, hp, hpc, t, ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact he ⟨p, t, hp, ht.trans (Nat.mul_comm _ _), dvd_mul_of_dvd_left hpc t⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro p hp ⟨t, ht⟩
    apply he
    exact ⟨p, t * p, hp, by rw [ht, Nat.mul_comm (p * p) t, Nat.mul_assoc],
      dvd_mul_of_dvd_right (Nat.dvd_mul_left p t) c⟩

/-- Strip repeated prime factors first, then absorb the conductor into the
labels and invoke the odd squarefree bound once on every remaining fiber. -/
theorem OddModel.level {C : ℕ} (hmodel : OddModel C)
    {E : IntermediateField ℚ ℂ} {c m : ℕ} (hc : 0 < c) (he : Even c)
    {ι : Type} [Fintype ι] [Nonempty ι] {a : ι → ℂ}
    (ha : ∀ i, a i ∈ E) (ha0 : ∀ i, a i ≠ 0)
    (hm : 0 < m) (hE : E ⊓ F (c * m) ≤ F c) :
    Bound (c * m) a ((C : ℝ) * c * Fintype.card ι)⁻¹ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hok : c.Coprime m ∧ Squarefree m
    · exact hmodel.coprime hE hc he hm hok.1 hok.2 ha ha0
    obtain ⟨p, t, hp, rfl, hpt⟩ := repeated_factor hok
    have ht := Nat.pos_of_mul_pos_right hm
    have hlt : t < t * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ht
    rw [← Nat.mul_assoc] at hE ⊢
    have hprev := ih t hlt ht (conductor_of_dvd hE (Nat.dvd_mul_right (c * t) p))
    exact Bound.repeated hE (Nat.mul_pos hc ht) hp (Nat.dvd_mul_right c t)
      (dvd_refl _) hpt ha (by positivity) hprev

/-- A finite common order need only be a multiple of the conductor. -/
theorem OddModel.finite_order {C : ℕ} (hmodel : OddModel C)
    {E : IntermediateField ℚ ℂ} {c M : ℕ} (hc : 0 < c) (he : Even c)
    (hM : 0 < M) (hd : c ∣ M) (hE : E ⊓ F M ≤ F c)
    {ι : Type} [Fintype ι] [Nonempty ι] {a : ι → ℂ}
    (ha : ∀ i, a i ∈ E) (ha0 : ∀ i, a i ≠ 0) :
    Bound M a ((C : ℝ) * c * Fintype.card ι)⁻¹ := by
  obtain ⟨m, rfl⟩ := hd
  exact hmodel.level hc he ha ha0 (Nat.pos_of_mul_pos_left hM) hE

end Unity.WeightedField
