module

public import UnityRelations.HeightLayersPrimes
public import UnityRelations.MiddleStep

/-! # Iterating the middle prime step to the full modulus -/

@[expose] public section
noncomputable section
namespace Unity.HeightLayers
open Unity.HeightModuli Unity.MiddleGoal Real

/-- Every middle prime incurs the same reciprocal charge, and the
uniform row bound applies throughout the induction. -/
theorem layers {A K B : ℝ} {r H N : ℕ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hb : ∀ z : ℕ, 0 < z → RowSpace.Bound B z ((z : ℝ)/z.totient))
    (hK : log (400*exp 1) + log (log (2*((2^r : ℕ) : ℝ))) +
      (log 2 + 2 * log B) + 12*A + 8 ≤ K)
    (hl : Leaf A K r H (n (2^r) N) (d (2^r) N)) :
    Node A K (1+12*log (800*exp 1)) r H (n (2^r) N) (m (2^r) N) (d (2^r) N) := by
  have hP := LeafBook.Batch.power_ge hr
  intro α τ _ U
  refine along (N := N) hP hl ?_ U
  intro p M D hp hm hdiv ih α' τ' _ W
  obtain ⟨hc, hmd⟩ := coprime hdiv
  have hM := Nat.mul_pos hp.pos hm
  have hz := Nat.mul_pos hM (d_pos (2^r) N)
  exact MiddleStep.step hr hA hp (n_pos _ _) hm (d_pos _ _) hc hmd hB
    (RowSampling.one_le_ratio _ hz) (hb _ hz) (price hP hdiv hM hK) ih W

end Unity.HeightLayers
end
