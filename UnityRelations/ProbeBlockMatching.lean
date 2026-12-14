module

public import UnityRelations.ProbeBlockDefs

@[expose] public section

noncomputable section
namespace Unity.ProbeBlock

open Finset Unity.RoughConnected Unity.HeightUpper.Harmonic
open scoped Classical

variable {s m : ℕ} {z z' : Fin s → ℂ} {c c' : Fin s → ℤ}

theorem Trial.matching (t : Trial m z c) (u : Trial m z' c') (h : t.record = u.record) :
    ∃ e : Equiv.Perm (Fin s), ∀ i, (t.B i).card = (u.B (e i)).card ∧
      t.a i = u.a (e i) ∧ ∀ p ∈ m.primeFactors, p ≤ (t.B i).card →
        proj p (m/p) (z i) = proj p (m/p) (z' (e i)) := by
  have he (b : Fin s × ℕ × (ℕ → ℂ)) :
      Fintype.card {i // t.entry i = b} = Fintype.card {i // u.entry i = b} := by
    have hh := congrArg (Multiset.count b) h
    simp only [Trial.record, Multiset.count_map, ← Finset.filter_val, Finset.card_val] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm (a := b)] using hh
  let e := fun b => Fintype.equivOfCardEq (he b)
  refine ⟨Equiv.ofFiberEquiv e, fun i => ?_⟩
  have hh := (Equiv.ofFiberEquiv_map e i).symm
  simp only [Trial.entry, Prod.mk.injEq] at hh
  refine ⟨hh.2.1, hh.1, fun p hp hq => ?_⟩
  have hq' := hh.2.1 ▸ hq
  simpa only [suffixAt, hp, hq, hq', and_self, ite_true] using congrFun hh.2.2 p

end Unity.ProbeBlock
end
