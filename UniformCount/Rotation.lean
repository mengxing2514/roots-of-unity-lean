import UniformCount.Score

/-!
The rotation estimate (9).  The unnormalised form also covers an empty
independent set and avoids divisions in later sums over several rows.
-/

namespace UniformCount

/-- Multiplication by the common nonzero factor preserves distinct subset sums. -/
theorem IndependentSums.rotate {G : Type} [Group G] {S : Finset G} {ρ : G →* ℂ}
    (hS : IndependentSums S ρ) (h : G) (hh : ρ h ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    IndependentSums S (fun s => ρ (h * s) * v) := by
  intro a b ha hb hab
  simp only [map_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hab
  exact hS a b ha hb (mul_left_cancel₀ hh (mul_right_cancel₀ hv hab))

namespace BitScore

variable (F : BitScore)

/-- The total increase is at most the sum of the increases measured at the
original multiset.  The indexing allows repeated values. -/
theorem add_bag_le {ι : Type} (s : Finset ι) (v : ι → ℂ) (B : Multiset ℂ) :
    F.H (B + bag s v) ≤ F.H B + ∑ i ∈ s, F.delta (v i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bag]
  | @insert i s hi ih =>
    have hadd : B + bag (insert i s) v = v i ::ₘ (B + bag s v) := by
      rw [bag, Finset.insert_val_of_notMem hi, Multiset.map_cons, Multiset.add_cons]
      rfl
    rw [hadd, Finset.sum_insert hi]
    have hstep := F.delta_anti (v i) (Multiset.le_add_right B (bag s v))
    unfold delta at hstep ih ⊢
    linarith

/-- For an independent family the loss of the marginal contributions is
bounded by the score of the original multiset. -/
theorem independent_loss_le {ι : Type} (s : Finset ι) (v : ι → ℂ)
    (hv : IndependentSums s v) (B : Multiset ℂ) :
    ∑ i ∈ s, (1 - F.delta (v i) B) ≤ F.H B := by
  have h := (F.mono (Multiset.le_add_left (bag s v) B)).trans (F.add_bag_le s v B)
  rw [F.independent s v hv] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact sub_le_iff_le_add.mpr h

/-- Equation (9), multiplied by the group order and the size of the
independent set.  Each fixed right translation permutes the whole group. -/
theorem rotation_bound {G : Type} [Group G] [Fintype G] (ρ : G →* ℂ)
    (hρ : ∀ g, ρ g ≠ 0) (S : Finset G) (hS : IndependentSums S ρ)
    (v : ℂ) (hv : v ≠ 0) (B : Multiset ℂ) :
    (S.card : ℝ) * (∑ g : G, (1 - F.delta (ρ g * v) B)) ≤
      (Fintype.card G : ℝ) * F.H B := by
  let loss : G → ℝ := fun g => 1 - F.delta (ρ g * v) B
  calc
    (S.card : ℝ) * (∑ g : G, loss g) = ∑ _s ∈ S, ∑ g : G, loss g := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ s ∈ S, ∑ h : G, loss (h * s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      exact (Equiv.sum_comp (Equiv.mulRight s) loss).symm
    _ = ∑ h : G, ∑ s ∈ S, loss (h * s) := Finset.sum_comm
    _ ≤ ∑ _h : G, F.H B := by
      refine Finset.sum_le_sum fun h _ => ?_
      exact F.independent_loss_le S _ (hS.rotate h (hρ h) hv) B
    _ = (Fintype.card G : ℝ) * F.H B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end BitScore
end UniformCount
