import UniformCount.FibreEntropyVector

/-!
The fibre estimate (C). The random vector in a fixed fibre may have
arbitrary multiplicities on the finite sample.  The independent fair vector
is realised by all subsets of the index set, each taken once.
-/

namespace UniformCount
noncomputable section
open scoped Classical
namespace Fibre

variable {Ω Γ ι α : Type}

private theorem cell_snd (s : Finset Ω) (t : Finset Γ) (z : Γ → α) (p : Ω × Γ) :
    cell (s ×ˢ t) (fun q => z q.2) p = s ×ˢ cell t z p.2 := by
  ext q
  simp only [mem_cell, Finset.mem_product, and_assoc]

private theorem log_prod {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (ht : t.Nonempty) :
    bitLog (s ×ˢ t).card = bitLog s.card + bitLog t.card := by
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  unfold bitLog
  rw [Finset.card_product, Nat.cast_mul, Real.log_mul hs' ht', add_div]

theorem ent_snd {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (ht : t.Nonempty)
    (z : Γ → α) : ent (s ×ˢ t) (fun p => z p.2) = ent t z := by
  have hm : mean (s ×ˢ t) (fun p => bitLog (cell (s ×ˢ t) (fun q => z q.2) p).card) =
      mean (s ×ˢ t) (fun p => bitLog s.card + bitLog (cell t z p.2).card) := by
    refine mean_congr fun p hp => ?_
    rw [cell_snd, log_prod hs (cell_nonempty z (Finset.mem_product.mp hp).2)]
  rw [ent, ent, hm, log_prod hs ht, mean_product]
  simp only [mean_const hs, mean_add, mean_const ht]
  ring

theorem conditional_vector [Fintype ι] {s : Finset Ω} {t : Finset Γ}
    (hs : s.Nonempty) (ht : t.Nonempty) (u : Ω → ι → Bool) (v : Γ → ι → Bool) (z : Γ → α) :
    3 / 4 * (ent s u + cond t v z) ≤
      cond (s ×ˢ t) (vectorSum u v) (fun p => z p.2) := by
  rw [cond_eq_mean, cond_eq_mean]
  have h := mean_mono (s := s ×ˢ t)
    (f := fun p => 3 / 4 * (ent s u + ent (cell t z p.2) v))
    (g := fun p => ent (cell (s ×ˢ t) (fun q => z q.2) p) (vectorSum u v)) (by
      intro p hp
      rw [cell_snd]
      exact vector_lower hs (cell_nonempty z (Finset.mem_product.mp hp).2) u v)
  rw [mean_product] at h
  simp only [mean_const hs, mean_const_mul, mean_add, mean_const ht] at h
  exact h

/-- A statistic of the second vector that can be recovered from the sum. -/
theorem recovered_bound [Fintype ι] {s : Finset Ω} {t : Finset Γ}
    (hs : s.Nonempty) (ht : t.Nonempty) (u : Ω → ι → Bool) (v : Γ → ι → Bool)
    (z : Γ → α) (hv : ∀ i, (hits t (fun b => v b i) false).card =
      (hits t (fun b => v b i) true).card)
    (he : ent t v = (Fintype.card ι : ℝ))
    (hz : ∀ b ∈ t, ∀ c ∈ t, v b = v c → z b = z c)
    (hrec : ∀ p ∈ s ×ˢ t, ∀ q ∈ s ×ˢ t, vectorSum u v p = vectorSum u v q → z p.2 = z q.2) :
    ent t z ≤ 3 * ((Fintype.card ι : ℝ) - ent s u) := by
  have hpair : ent (s ×ˢ t) (fun p => (vectorSum u v p, z p.2)) =
      ent (s ×ˢ t) (vectorSum u v) := by
    apply ent_eq_of_iff
    intro p hp q hq
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (hrec p hp q hq h)⟩
  rw [ent_pair, ent_snd hs ht] at hpair
  have hz' : ent t (fun b => (v b, z b)) = ent t v := by
    apply ent_eq_of_iff
    intro b hb c hc
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (hz b hb c hc h)⟩
  rw [ent_pair, he] at hz'
  linarith only [hpair, hz', conditional_vector hs ht u v z, vector_upper hs ht u v hv]


/-- Membership vector of a subset of the index set. -/
def mask (a : Finset ι) (i : ι) : Bool := decide (i ∈ a)

theorem mask_injective : Function.Injective (mask (ι := ι)) := by
  intro a b h
  ext i
  have hh := congrFun h i
  simpa [mask] using hh

variable [Fintype ι]

theorem mask_entropy :
    ent (Finset.univ : Finset ι).powerset mask = (Fintype.card ι : ℝ) := by
  rw [ent_eq_bitLog_of_injOn mask_injective.injOn, Finset.card_powerset,
    Finset.card_univ, bitLog, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ logTwo_pos.ne']

theorem mask_fair (i : ι) :
    (hits (Finset.univ : Finset ι).powerset (fun a => mask a i) false).card =
    (hits (Finset.univ : Finset ι).powerset (fun a => mask a i) true).card := by
  refine Finset.card_bij' (fun a _ => insert i a) (fun b _ => b.erase i) ?_ ?_ ?_ ?_
  · intro a _
    simp [mask]
  · intro b _
    simp [mask]
  · intro a ha
    have h : i ∉ a := by simpa [mask] using (mem_hits.mp ha).2
    exact Finset.erase_insert h
  · intro b hb
    have h : i ∈ b := by simpa [mask] using (mem_hits.mp hb).2
    exact Finset.insert_erase h

/-- The linear statistic on binary vectors. -/
def T (v : ι → ℂ) (a : ι → Bool) : ℂ := ∑ i, if a i then v i else 0

theorem T_mask (v : ι → ℂ) (a : Finset ι) :
    T v (mask a) = ∑ i ∈ a, v i := by
  simp [T, mask]

theorem T_sum (v : ι → ℂ) (u : Ω → ι → Bool) (p : Ω × Finset ι) :
    (∑ i, vectorSum u mask p i • v i) = T v (u p.1) + ∑ i ∈ p.2, v i := by
  rw [← T_mask v p.2, T, T, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : u p.1 i <;> cases k : mask p.2 i <;> simp [vectorSum, bitSum, h, k, two_mul]

end Fibre

/-- Equation (C).  The sample may have repetitions of the same bit vector,
and neither nonzero weights nor any independence of its coordinates is assumed. -/
theorem fibre_entropy_bound {Ω ι : Type} [Fintype ι] (s : Finset Ω) (hs : s.Nonempty)
    (u : Ω → ι → Bool) (v : ι → ℂ)
    (hfix : ∀ w ∈ s, ∀ z ∈ s, (∑ i, if u w i then v i else 0) =
      ∑ i, if u z i then v i else 0) :
    entropyScore.H (bag Finset.univ v) ≤ 3 * ((Fintype.card ι : ℝ) - ent s u) := by
  rw [entropyScore_bag_eq_ent]
  have ht : (Finset.univ : Finset ι).powerset.Nonempty :=
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  refine Fibre.recovered_bound hs ht u Fibre.mask (fun b => ∑ i ∈ b, v i)
    Fibre.mask_fair Fibre.mask_entropy ?_ ?_
  · intro b _ c _ h
    rw [Fibre.mask_injective h]
  · intro p hp q hq h
    have he : Fibre.T v (u p.1) = Fibre.T v (u q.1) :=
      hfix p.1 (Finset.mem_product.mp hp).1 q.1 (Finset.mem_product.mp hq).1
    have hh := congrArg (fun a : ι → ℕ => ∑ i, a i • v i) h
    change (∑ i, Fibre.vectorSum u Fibre.mask p i • v i) =
      ∑ i, Fibre.vectorSum u Fibre.mask q i • v i at hh
    rw [Fibre.T_sum, Fibre.T_sum, he] at hh
    exact add_left_cancel hh

end
end UniformCount
