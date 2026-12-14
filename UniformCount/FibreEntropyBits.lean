import UniformCount.FibreEntropyCalc

/-! Entropy of a single coordinate, with multiplicities given by finite samples. -/

namespace UniformCount.Fibre
noncomputable section
open scoped Classical

variable {Ω Γ α : Type}

def hits (s : Finset Ω) (x : Ω → α) (a : α) := s.filter (fun w => x w = a)

@[simp] theorem mem_hits {s : Finset Ω} {x : Ω → α} {a : α} {w : Ω} :
    w ∈ hits s x a ↔ w ∈ s ∧ x w = a := Finset.mem_filter

theorem ent_scaled (s : Finset Ω) (x : Ω → α) (t : Finset α)
    (h : ∀ w ∈ s, x w ∈ t) :
    (s.card : ℝ) * ent s x = weight s.card - ∑ a ∈ t, weight (hits s x a).card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hits]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hsum : ∑ w ∈ s, bitLog (cell s x w).card = ∑ a ∈ t, weight (hits s x a).card := by
    rw [← Finset.sum_fiberwise_of_maps_to h]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ∑ w ∈ hits s x a, bitLog (cell s x w).card = weight (hits s x a).card
    calc
      _ = ∑ _w ∈ hits s x a, bitLog (hits s x a).card := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hx := (mem_hits.mp hw).2
        simp only [cell, hx, hits]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, bitLog, weight, mul_div_assoc]
  rw [ent, mean, mul_sub, mul_div_cancel₀ _ hn, hsum, bitLog, weight, mul_div_assoc]

theorem bit_card (s : Finset Ω) (u : Ω → Bool) :
    (s.card : ℝ) = ((hits s u false).card : ℝ) + (hits s u true).card := by
  have h : s = hits s u false ∪ hits s u true := by
    ext w
    cases hw : u w <;> simp [hw]
  have d : Disjoint (hits s u false) (hits s u true) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have k := (mem_hits.mp hw').2
    simp [(mem_hits.mp hw).2] at k
  exact_mod_cast (congrArg Finset.card h).trans (Finset.card_union_of_disjoint d)

theorem ent_bit (s : Finset Ω) (u : Ω → Bool) :
    (s.card : ℝ) * ent s u = cost (hits s u false).card (hits s u true).card := by
  rw [ent_scaled s u Finset.univ (fun _ _ => Finset.mem_univ _), Fintype.sum_bool,
    bit_card s u, cost]
  ring

def bitSum (u : Ω → Bool) (v : Γ → Bool) (p : Ω × Γ) : ℕ :=
  (u p.1).toNat + (v p.2).toNat

theorem sum_counts (s : Finset Ω) (t : Finset Γ) (u : Ω → Bool) (v : Γ → Bool) :
    (hits (s ×ˢ t) (bitSum u v) 0).card =
      (hits s u false).card * (hits t v false).card ∧
    (hits (s ×ˢ t) (bitSum u v) 1).card =
      (hits s u false).card * (hits t v true).card + (hits s u true).card * (hits t v false).card ∧
    (hits (s ×ˢ t) (bitSum u v) 2).card =
      (hits s u true).card * (hits t v true).card := by
  have h0 : hits (s ×ˢ t) (bitSum u v) 0 = hits s u false ×ˢ hits t v false := by
    ext ⟨w, z⟩
    cases h : u w <;> cases k : v z <;> simp [bitSum, h, k]
  have h1 : hits (s ×ˢ t) (bitSum u v) 1 =
      (hits s u false ×ˢ hits t v true) ∪ (hits s u true ×ˢ hits t v false) := by
    ext ⟨w, z⟩
    cases h : u w <;> cases k : v z <;> simp [bitSum, h, k]
  have hd : Disjoint (hits s u false ×ˢ hits t v true) (hits s u true ×ˢ hits t v false) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h := (mem_hits.mp (Finset.mem_product.mp hp).1).2
    have k := (mem_hits.mp (Finset.mem_product.mp hq).1).2
    simp [h] at k
  have h2 : hits (s ×ˢ t) (bitSum u v) 2 = hits s u true ×ˢ hits t v true := by
    ext ⟨w, z⟩
    cases h : u w <;> cases k : v z <;> simp [bitSum, h, k]
  rw [h0, h1, h2, Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product, and_self]

theorem ent_sum_scaled (s : Finset Ω) (t : Finset Γ) (u : Ω → Bool) (v : Γ → Bool) :
    ((s.card : ℝ) * t.card) * ent (s ×ˢ t) (bitSum u v) =
      ((s.card : ℝ) * t.card) * (ent s u + ent t v) -
      cost ((hits s u false).card * ((hits t v true).card : ℝ))
        ((hits s u true).card * ((hits t v false).card : ℝ)) := by
  have hh : ∀ p ∈ s ×ˢ t, bitSum u v p ∈ ({0, 1, 2} : Finset ℕ) := by
    intro p _
    cases h : u p.1 <;> cases k : v p.2 <;> simp [bitSum, h, k]
  obtain ⟨h0, h1, h2⟩ := sum_counts s t u v
  have he := ent_scaled (s ×ˢ t) (bitSum u v) _ hh
  rw [Finset.card_product, Nat.cast_mul, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2] at he
  simp only [Nat.cast_add, Nat.cast_mul] at he
  rw [he, ← add_assoc (weight _)]
  have hprod : ((s.card : ℝ) * t.card) * (ent s u + ent t v) =
      (t.card : ℝ) * cost (hits s u false).card (hits s u true).card +
      (s.card : ℝ) * cost (hits t v false).card (hits t v true).card := by
    rw [← ent_bit, ← ent_bit]
    ring
  rw [hprod, bit_card s u, bit_card t v]
  exact mixed_identity _ _ _ _

theorem sum_lower {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (ht : t.Nonempty)
    (u : Ω → Bool) (v : Γ → Bool) :
    3 / 4 * (ent s u + ent t v) ≤ ent (s ×ˢ t) (bitSum u v) := by
  have hn : 0 < (s.card : ℝ) * t.card := by exact_mod_cast Nat.mul_pos hs.card_pos ht.card_pos
  apply le_of_mul_le_mul_left _ hn
  rw [ent_sum_scaled]
  have h := loss_bound (Nat.cast_nonneg (α := ℝ) (hits s u false).card)
    (Nat.cast_nonneg (hits s u true).card) (Nat.cast_nonneg (hits t v false).card)
    (Nat.cast_nonneg (hits t v true).card)
  rw [← bit_card, ← bit_card, ← ent_bit, ← ent_bit] at h
  linarith only [h]

theorem sum_upper {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty) (ht : t.Nonempty)
    (u : Ω → Bool) (v : Γ → Bool) (hv : (hits t v false).card = (hits t v true).card) :
    ent (s ×ˢ t) (bitSum u v) ≤ 3 / 2 := by
  have hn : 0 < (s.card : ℝ) * t.card := by exact_mod_cast Nat.mul_pos hs.card_pos ht.card_pos
  apply le_of_mul_le_mul_left _ hn
  rw [ent_sum_scaled, hv, cost_scale, ← ent_bit]
  have htv := ent_bit t v
  rw [hv, cost_self (by positivity)] at htv
  have htcard := bit_card t v
  rw [hv] at htcard
  have hu := cost_le (Nat.cast_nonneg (α := ℝ) (hits s u false).card)
    (Nat.cast_nonneg (hits s u true).card)
  rw [← ent_bit, ← bit_card] at hu
  have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (hits t v true).card)
  have h2 := congrArg (fun x : ℝ => (s.card : ℝ) * x) htv
  rw [htcard] at h2 ⊢
  linarith only [h1, h2]

end
end UniformCount.Fibre
