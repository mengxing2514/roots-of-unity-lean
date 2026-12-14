module

public import UnityRelations.WordDomRows
public import UnityRelations.FieldEmbedding

@[expose] public section
noncomputable section
namespace Unity.WeightedField

open Unity.CyclotomicSlice Unity.Correlation Unity.HeavyRows

variable {D : IntermediateField ℚ ℂ} {n d m : ℕ} {ι : Type} {a : ι → ℂ}
    {M : Model} {e : Embedding D n a M} {r : ℝ}

/-- A new prime costs one factor `1 + moment M.f (d + 1)` per step
in the choice of the uniform weight. -/
theorem Dom.step (h : Dom e r) (hr : 0 ≤ r) (S : Slice n (d + 1))
    (hD : Fresh D m) (hn : 0 < n) (hp : (d + 1).Prime)
    (hnm : n * (d + 1) ∣ m) (hpn : ¬ (d + 1) ∣ n) :
    Dom (e.step S hD hn hp hnm hpn) (r / (1 + moment M.f (d + 1))) :=
  h.from_rows hr S (e.step S hD hn hp hnm hpn) fun _ _ hs =>
    e.exists_shift S hD hn hp hnm hpn hs

end Unity.WeightedField
end
