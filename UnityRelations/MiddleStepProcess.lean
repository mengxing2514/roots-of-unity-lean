module

public import UnityRelations.MiddleBranch
public import UnityRelations.MiddleChildren

/-!
# Routing and processing all the children of one split

Charge each surviving sample for its own retired occurrences. Their
coefficient and root costs will be paid from the unused main term.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleStep
open Unity.LeafBook Unity.MiddleScan Unity.MiddleRoutes Unity.MiddleAxis
open Unity.MiddleGoal Unity.MiddleBranch Finset
open scoped Classical

variable {α τ : Type} [Fintype τ] {r H n m d p : ℕ} [NeZero p]
    {A K D B ρ : ℝ} {u : Fin p → ℂ}

private theorem price {a b c x y z v q : ℝ}
    (ha : a ≤ b + 6 * (z/q + v))
    (hb : b ≤ c + x) (hc : x + K*v ≤ K*y + D*z + 6*z/q + 2*v) :
    a + K*v ≤ c + K*y + (D + 12/q)*z + 8*v := by
  simp only [div_eq_mul_inv] at ha hc ⊢
  linarith only [ha, hb, hc]

theorem process (hp : p.Prime) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hc : p.Coprime (n*(m*d))) (hmd : (p*m).Coprime d)
    (ih : Node A K D r H n m d) (U : Batch α H)
    (g : τ → ℂ) (hg : Function.Injective g) (hgp : ∀ t, g t ^ n = 1)
    (E : τ → Multiset ℂ) (hE : ∀ t, ∀ z ∈ E t, z ^ (p*m) = 1)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) (ho : Monotone (N m E u))
    (L : α → τ → Row) (S : ∀ w t, Scan u (rows m d u (L w t)))
    (hfit : ∀ w ∈ U.s, ∀ t, projected (p*m) d (L w t) ≤ E t)
    (hL : ∀ w ∈ U.s, ∀ t, ∀ z ∈ L w t,
      z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H)
    (b : U.book.I → ℂ) (β : ℂ)
    (heq : ∀ w ∈ U.s, form U.book b w + (∑ t, g t * value (L w t)) = β) :
    ∃ V : Batch α H, U.Next V ∧
      (∀ t j, KnownRow V.s V.book (fun w => (S w t).A j)) ∧
      (∀ t j, KnownRow V.s V.book (fun w => (S w t).B j)) ∧
      (∃ e₀ : τ → Fin p → Fin p,
        ∀ w ∈ V.s, ∀ t j, (S w t).B j ≠ 0 → (S w t).e j = e₀ t j) ∧
      ∀ w ∈ V.s, V.book.size + width (R S w) ≤ U.book.size + width (L w) ∧
        U.score A r + K * width (R S w) ≤
          V.score A r + K * width (L w) + (D + 12/(p:ℝ)) * mass E + 8 * width (R S w) := by
  have hc' := (Nat.coprime_mul_iff_right.mp hc).2
  have hpm := (Nat.coprime_mul_iff_right.mp hc').1
  have hpow : ∀ w ∈ U.s, ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1 :=
    fun w hw t z hz => (hL w hw t z hz).1
  obtain ⟨s, hs, hne, E', hE', hmass, hroute⟩ :=
    route hp hpm hmd hu hi ho hE U.ne L S hpow hfit
  let T := U.cut s hs hne
  have hut : U.Next T := U.next_cut s hs hne
  obtain ⟨b', β', heq'⟩ := equations hp hn hm hd hc hu hi S U.book g hgp b β hpow heq
  obtain ⟨V, htv, hA₁, hB₁, he₀, hbudget⟩ :=
    MiddleChildren.run ih T g hg hgp E' hE' (A₁ S) (B₁ S) (fun w t => (S w t).e)
      (fun w _ t => (S w t).A_zero) (fun w _ t => (S w t).B_zero)
      (fun j hj w _ t => (S w t).earlier j hj)
      (fun j w hw t => (hroute w hw).1 j t)
      (fun j w hw => valid_child hc' S w (hL w (hs hw)) j)
      (fun j w _ t => (S w t).child_ok j)
      b' β' (fun j w hw => heq' j w (hs hw))
  refine ⟨V, hut.trans htv, hA₁, hB₁, he₀, ?_⟩
  intro w hw
  have hws : w ∈ s := htv.1 hw
  have hwu := hs hws
  obtain ⟨hsize, hscore⟩ := hbudget w hw
  constructor
  · change V.book.size ≤ U.book.size + _ at hsize
    have he := width_eq hp hc' hu hi S w (hpow w hwu)
    omega
  · have hcst : U.score A r ≤ T.score A r +
        6 * ((mass E : ℝ) / p + width (R S w)) := by
      have h₀ : U.score A r - T.score A r = Real.log U.s.card - Real.log s.card :=
        U.cut_score s hs hne
      have h₁ := (hroute w hws).2
      rw [width_retired, Nat.cast_sum]
      linarith only [h₀, h₁]
    exact price hcst hscore (charge_le K D hp hpm hmd hu hi ho (sum_N hp hpm hu hi hE)
      hmass S w (hpow w hwu) (hfit w hwu))

end Unity.MiddleStep
end
