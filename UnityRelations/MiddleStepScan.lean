module

public import UnityRelations.MiddleScan
public import UnityRelations.MiddleBranch

/-! Supply the scan with a valid row even away from the chosen family. -/

@[expose] public section
noncomputable section
namespace Unity.MiddleStep
open Unity.LeafBook Unity.MiddleScan Unity.MiddleRoutes Unity.MiddleAxis
open Unity.MiddleGoal Unity.MiddleBranch Finset
open scoped Classical

variable {α τ : Type} [Fintype τ] {r H n m d p : ℕ} [NeZero p]
    {A K D B ρ : ℝ} {u : Fin p → ℂ}

omit [Fintype τ] in
theorem scans (hp : p.Prime) (hc : p.Coprime (m*d))
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u)
    (U : Batch α H) (L : α → τ → Row)
    (hL : ∀ w ∈ U.s, ∀ t, ∀ z ∈ L w t,
      z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H)
    (hz : ∀ w ∈ U.s, ∀ t, NoZero (L w t)) :
    ∃ M : α → τ → Row, (∀ w ∈ U.s, M w = L w) ∧
      Nonempty (∀ w t, Scan u (rows m d u (M w t))) := by
  obtain ⟨w₀, hw₀⟩ := U.ne
  let f : α → α := fun w => if w ∈ U.s then w else w₀
  have hf (w : α) : f w ∈ U.s := by
    unfold f
    split
    · assumption
    · exact hw₀
  refine ⟨fun w => L (f w), fun w hw => by simp [f, hw], ⟨fun w t => ?_⟩⟩
  apply Classical.choice
  apply exists_scan hp.two_le u _ (sum_digits hp hu hi)
  rw [restore_rows hp hc hu hi (fun z h => (hL (f w) (hf w) t z h).1)]
  exact hz _ (hf w) t

end Unity.MiddleStep
end
