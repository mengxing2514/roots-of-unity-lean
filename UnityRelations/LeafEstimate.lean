module

public import UnityRelations.LeafBalance
public import UnityRelations.LeafSelect

/-!
# The estimate at a leaf

After selecting a common tuple of root multisets we register each new
occurrence. The two terms that depend on the old equations are paid
by the change of the potential. Only a constant cost and the logarithm
of the Euler product remain per new term.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafEstimate
open Unity.LeafBook Unity.LeafPotential Unity.LeafSelect Unity.MiddleGoal Finset Real
open scoped Classical

variable {n d H r : ℕ} {A K B C ρ : ℝ}

theorem leaf
    (hr : 1 ≤ r) (hG : LeafGeometry.Bound C (2 ^ r)) (hC : 0 ≤ C)
    (hR : RowSpace.Bound B d ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, (2 ^ r) ^ 20 < p)
    (hdp : ∀ p ∈ d.primeFactors, p ≤ 2 ^ r)
    (hdlog : log (d : ℝ) ≤ log 4 * ((2 ^ r : ℕ) : ℝ)) (hH₁ : 1 ≤ H) (hH : H ≤ 2 ^ r)
    (hA : K' B C + 3 ≤ A) (hK : 12*A + log ρ + K' B C ≤ K) :
    Leaf A K r H n d := by
  intro α τ _ U g hi hg L w m hm hι hL hw hz b β heq
  obtain ⟨s, hs, hne, j, M, hM, hscore⟩ :=
    LeafSelect.select hr hG hC hR hB hρ hn hd hc hnp hdp hdlog hH₁ hH
      U g hi hg L w m hm hι hL hw hz b β heq
  let T := U.cut s hs hne
  have htm : ∑ i, (M i).card = m := by
    let x := hne.choose
    have hx : x ∈ s := hne.choose_spec
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hL x (hs hx)).total
    rw [← (hM x hx).1 i, Multiset.card_map]
  obtain ⟨J, fi, Q, c, hJ, hvar, hsum, hread⟩ := LeafRegister.register (H := H) (s := s)
    L M g (fun x hx => (hM x hx).1) (fun x hx i z hz' => ((hL x (hs hx)).coeff i z hz').2)
  have hcard := hJ.trans htm
  have hj (x : α) (hx : x ∈ T.s) :
      (j:ℝ) * Fintype.card J ≤ (2:ℝ)^r * LeafSelect.e T b (2^r) x := by
    rw [hcard]
    exact (hM x hx).2
  have he (x : α) (hx : x ∈ T.s) :
      form T.book b x + (∑ i, (c x i:ℂ) * Q i) = β := by
    rw [hsum x hx]
    exact heq x (hs hx)
  obtain ⟨V, hv, hvn, hknown, hvscore⟩ := LeafBalance.advance
    (zero_le_one.trans (one_le_K' hB hC)) hA hr hH T b Q β c hvar he j hj
  rw [hcard] at hvn hvscore
  refine ⟨V, (U.next_cut s hs hne).trans hv, hread _ hv.1 V.book hknown, hvn.le, ?_⟩
  have hcut : U.score A r - T.score A r = log U.s.card - log s.card :=
    U.cut_score s hs hne
  change T.score A r + K' B C *
    ((j:ℝ)*m + delta U.book.a b (2^r) / r) ≤ V.score A r + 12*A*m at hvscore
  linarith only [hcut, hscore, hvscore, mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg m)]

end Unity.LeafEstimate
