module

public import UnityRelations.WordDefs

@[expose] public section

namespace Unity.Words

open Unity.RootColour

/-- A finite multiset of roots has a common positive exponent. -/
theorem common_order {s : Multiset ℂ} (hr : ∀ z ∈ s, IsRoot z) :
    ∃ n : ℕ, 0 < n ∧ OnRoots n s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp [OnRoots]⟩
  | cons z s ih =>
    obtain ⟨m, hm, hz⟩ := hr z (Multiset.mem_cons_self _ _)
    obtain ⟨n, hn, hs⟩ := ih (fun x hx => hr x (Multiset.mem_cons_of_mem hx))
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · rw [pow_mul, hz, one_pow]
    · rw [Nat.mul_comm m n, pow_mul, hs x hx, one_pow]

private theorem scaled_sum (b : ℂ) (s : Multiset ℂ) :
    (s.map (fun z => b * z)).sum = b * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]

/-- Multiplying a cover of the fibre over one by a root covers its fibre.
Every nonempty submultiset of a normalised word maps back to a nonempty
submultiset of the original word. -/
theorem scaled_cover {β : ℂ} (hb : IsRoot β) (k : ℕ)
    (A : Finset (Multiset ℂ)) (ha : ∀ s ∈ sumFibre 1 k, s ∈ A) :
    ∃ B : Finset (Multiset ℂ), B.card ≤ A.card ∧ ∀ s ∈ sumFibre β k, s ∈ B := by
  classical
  refine ⟨A.image (fun t => t.map (fun z => β * z)), Finset.card_image_le, ?_⟩
  rintro s ⟨hcard, hroots, hsum, hfree⟩
  have hback : (s.map (fun z => β⁻¹ * z)).map (fun z => β * z) = s := by
    simp only [Multiset.map_map, Function.comp_def, mul_inv_cancel_left₀ hb.ne_zero,
      Multiset.map_id']
  refine Finset.mem_image.mpr ⟨s.map (fun z => β⁻¹ * z), ha _ ?_, hback⟩
  refine ⟨(Multiset.card_map _ _).trans hcard, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨m, hm, he⟩ := hb
    obtain ⟨n, hn, hz'⟩ := hroots z hz
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [mul_pow, inv_pow, pow_mul, he, one_pow, inv_one, one_mul,
      Nat.mul_comm m n, pow_mul, hz', one_pow]
  · rw [scaled_sum, hsum, inv_mul_cancel₀ hb.ne_zero]
  · intro a hle hne hzero
    have hsub : a.map (fun z => β * z) ≤ s := (Multiset.map_le_map hle).trans hback.le
    apply hfree _ hsub (fun h => hne (Multiset.map_eq_zero.mp h))
    rw [scaled_sum, hzero, mul_zero]

end Unity.Words
