module

public import UnityRelations.MiddleStepScan
public import UnityRelations.MiddleStepProcess
public import UnityRelations.MiddleStepRetire

/-!
# Adding one middle prime

The cost of the retired rows uses the part of the main term saved by
not sending them to a child. The remaining overhead is twelve times
the number of available slots divided by the prime.
-/

@[expose] public section
noncomputable section
namespace Unity.MiddleStep
open Unity.LeafBook Unity.MiddleScan Unity.MiddleRoutes Unity.MiddleAxis
open Unity.MiddleGoal Unity.MiddleBranch Finset
open scoped Classical

theorem step {r H n m d p : ℕ} {A K D B ρ : ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hp : p.Prime)
    (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hc : p.Coprime (n*(m*d))) (hmd : (p*m).Coprime d)
    (hB : 1 ≤ B) (hρ : 1 ≤ ρ) (hb : RowSpace.Bound B ((p*m)*d) ρ)
    (hK : Real.log ρ + (Real.log 2 + 2 * Real.log B) + 12*A + 8 ≤ K)
    (ih : Node A K D r H n m d) :
    Node A K (D + 12/(p:ℝ)) r H n (p*m) d := by
  intro α τ inst U g hg hgp E hE L hfit hL hz b β heq
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hc' := (Nat.coprime_mul_iff_right.mp hc).2
  obtain ⟨u, hu, hi, ho⟩ := exists_sorted hp m E
  obtain ⟨M, hM, ⟨S⟩⟩ := scans hp hc' hu hi U L hL hz
  have hvalid : ∀ w ∈ U.s, ∀ t, ∀ z ∈ M w t,
      z.1 ^ (p*m*d) = 1 ∧ 0 < z.2.natAbs ∧ z.2.natAbs ≤ H := by
    intro w hw
    rw [hM w hw]
    exact hL w hw
  obtain ⟨V, huv, hX, hY, ⟨e₀, he₀⟩, hsent⟩ :=
    process hp hn hm hd hc hmd ih U g hg hgp E hE hu hi ho M S
      (fun w hw => by rw [hM w hw]; exact hfit w hw) hvalid b β
      (fun w hw => by rw [hM w hw]; exact heq w hw)
  obtain ⟨W, hvw, hrows, hret⟩ :=
    retire hr hA hp hc' hu hi hB hρ hb V M S e₀ hX hY he₀
      (fun w hw => hvalid w (huv.1 hw))
  have huw := huv.trans hvw
  refine ⟨W, huw, ?_, ?_⟩
  · intro t
    exact (hrows t).congr (fun w hw => congrFun (hM w (huw.1 hw)) t)
  · intro w hw
    obtain ⟨hs, hcst⟩ := hsent w (hvw.1 hw)
    obtain ⟨hs', hcst'⟩ := hret w hw
    rw [← hM w (huw.1 hw)]
    refine ⟨hs'.le.trans hs, ?_⟩
    have hpay := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (width (R S w)))
    linarith only [hcst, hcst', hpay]

end Unity.MiddleStep
end
