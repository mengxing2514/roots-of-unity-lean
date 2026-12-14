module

public import UnityRelations.MiddleBranchDefs
public import UnityRelations.MiddleChildrenDefs

@[expose] public section

noncomputable section
namespace Unity.MiddleBranch

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis Unity.MiddleRoutes
open scoped Classical

open Unity.MiddleChildren Unity.MiddleGoal Unity.LeafBook

variable {α τ : Type} {p m d H k : ℕ} [NeZero p] {u : Fin p → ℂ} {L : α → τ → Row}

theorem valid_child (hc : p.Coprime (m*d)) (S : ∀ w t, Scan u (rows m d u (L w t)))
    (w : α) (hL : ∀ t, ∀ z ∈ L w t,
       z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H) (j : Fin p) (t : τ) :
    ∀ z ∈ Y (A₁ S) (B₁ S) j w t,
      z.1 ^ (m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H := by
  intro z hz
  rcases Multiset.mem_add.mp hz with ha | hb
  · exact valid_letter hc (hL t) u j (Multiset.mem_of_le (sub_A (S w t) j) ha)
  · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hb
    have h := valid_letter hc (hL t) u ((S w t).e j) (Multiset.mem_of_le (sub_B (S w t) j) hx)
    simpa only [negate,Int.natAbs_neg] using h

variable [Fintype τ] {s : Finset α}

/-- The old readouts and target are common to every sample. The earlier
B rows contribute to the old part of the child equation. -/
theorem equations (hp : p.Prime) (hk : 0 < k) (hm : 0 < m) (hd : 0 < d)
    (hc : p.Coprime (k*(m*d))) (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u)
    (S : ∀ w t, Scan u (rows m d u (L w t))) (U : Book α) (g : τ → ℂ)
    (hg : ∀ t, g t ^ k = 1) (b : U.I → ℂ) (β : ℂ)
    (hpow : ∀ w ∈ s, ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1)
    (heq : ∀ w ∈ s, form U b w + (∑ t, g t * value (L w t)) = β) :
    ∃ b' : Fin p → U.I → ℂ, ∃ β' : Fin p → ℂ,
      ∀ j, ∀ w ∈ s, form U (b' j) w -
        (∑ i ∈ univ.filter (· < j), ∑ t, g t * value (B₁ S w t i)) +
        (∑ t, g t * value (Y (A₁ S) (B₁ S) j w t)) = β' j := by
  obtain ⟨D,_,hD⟩ := exists_maps hp hk hm hd hc hu hi
  refine ⟨fun j i => D j (b i),fun j => D j β,fun j w hw => ?_⟩
  have h := hD (U.c w) b g (L w) β hg (hpow w hw) (heq w hw) j
  have hs :
      (∑ t, g t * (value (rows m d u (L w t) j) - value (rows m d u (L w t) 0))) =
      (∑ t, g t * value (Y (A₁ S) (B₁ S) j w t)) -
      ∑ i ∈ univ.filter (· < j), ∑ t, g t * value (B₁ S w t i) := by
    rw [sum_comm (s := univ.filter (· < j)) (t := (univ : Finset τ)), ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [(S w t).difference, mul_sub, Finset.mul_sum]
    rfl
  rw [hs] at h
  refine Eq.trans ?_ h
  simp only [form]
  ring

end Unity.MiddleBranch
end
