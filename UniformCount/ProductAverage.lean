import UniformCount.Score

namespace UniformCount

/-- Replacing a fixed coordinate by a fresh uniform value preserves the sum
after accounting for the number of choices of the extra value. -/
theorem sum_update_coordinate_eq {I G : Type} [Fintype I] [DecidableEq I] [Fintype G]
    (a : I) (f : (I → G) → ℝ) :
    (∑ ω : I → G, ∑ g : G, f (Function.update ω a g)) =
      (Fintype.card G : ℝ) * ∑ ω : I → G, f ω := by
  let swap : ((I → G) × G) → (I → G) × G := fun x =>
    (Function.update x.1 a x.2, x.1 a)
  have hi : Function.Involutive swap := by
    intro x
    simp [swap, Function.update_idem]
  calc
    _ = ∑ x : (I → G) × G, f x.1 := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (hi.toPerm swap) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A bound for each single coordinate average gives the same bound for the full average. -/
theorem sum_update_coordinate_le {I G : Type} [Fintype I] [DecidableEq I]
    [Fintype G] [Nonempty G] (a : I) (f : (I → G) → ℝ) (c : ℝ)
    (h : ∀ ω : I → G, (∑ g : G, f (Function.update ω a g)) ≤ (Fintype.card G : ℝ) * c) :
    (∑ ω : I → G, f ω) ≤ (Fintype.card (I → G) : ℝ) * c := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hG
  rw [← sum_update_coordinate_eq a f, mul_left_comm]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun ω _ => h ω)

/-- Each other index matches exactly one of the possible new colors at the chosen index. -/
private theorem sum_update_collision {I C : Type} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (a : I) (ψ : I → C) :
    (∑ g : C, ((Finset.univ.filter (fun b : I =>
      b ≠ a ∧ Function.update ψ a g b = Function.update ψ a g a)).card : ℝ)) =
      (Fintype.card I : ℝ) - 1 := by
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : I, if b ≠ a then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro b _
      by_cases hb : b = a
      · simp [hb]
      · simp [hb, Function.update_of_ne]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      simp

/-- Total number of ordered pairs of distinct indices with the same color,
summed over all functions. The formula also covers the empty index type. -/
theorem sum_collision_count_eq (I C : Type) [Fintype I] [DecidableEq I] [Fintype C]
    [Nonempty C] [DecidableEq C] :
    (∑ ψ : I → C, ∑ a : I, ((Finset.univ.filter (fun b : I => b ≠ a ∧ ψ b = ψ a)).card : ℝ)) =
      (Fintype.card (I → C) : ℝ) *
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) / (Fintype.card C : ℝ)) := by
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mul_div_assoc, eq_div_iff hC.ne', mul_comm _ (Fintype.card C : ℝ),
    Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ _ : I, (Fintype.card (I → C) : ℝ) * ((Fintype.card I : ℝ) - 1) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [← sum_update_coordinate_eq a (fun ψ : I → C =>
        ((Finset.univ.filter (fun b : I => b ≠ a ∧ ψ b = ψ a)).card : ℝ))]
      simp only [sum_update_collision, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]

end UniformCount
