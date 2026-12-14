module

public import UnityRelations.MiddleBranchEquations
public import UnityRelations.MiddleBranchSize

@[expose] public section

noncomputable section
namespace Unity.MiddleBranch

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis Unity.MiddleRoutes
open scoped Classical

open Unity.MiddleChildren Unity.MiddleGoal Unity.LeafBook

variable {α τ : Type} {p m d H k : ℕ} [NeZero p] {u : Fin p → ℂ} {L : α → τ → Row}

variable [Fintype τ]

/-- Reassemble the child budgets with the main term for the retired rows. -/
theorem charge_le {E : τ → Multiset ℂ} {E' : Fin p → τ → Multiset ℂ}
    (K D : ℝ) (hp : p.Prime) (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u)
    (ho : Monotone (N m E u)) (ht : ∑ i, N m E u i = mass E)
    (hmass : (∑ j, mass (E' j)) = mass E)
    (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α)
    (hpow : ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1)
    (hfit : ∀ t, projected (p*m) d (L w t) ≤ E t) :
    (∑ j, MiddleChildren.charge K D E' (A₁ S) (B₁ S) j w) + K * width (R S w) ≤
      K * width (L w) + D * mass E + 6 * (mass E : ℝ) / p + 2 * width (R S w) := by
  have hpm := hc.mul_right (Nat.coprime_mul_iff_left.mp hd).1
  have hw := width_eq hp hpm hu hi S w hpow
  have hf := flags_le hc hd ho ht S w hpow hfit
  simp only [MiddleChildren.charge, sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, hmass]
  rw [← hw,Nat.cast_add,mul_add]
  linarith only [hf]

end Unity.MiddleBranch
end
