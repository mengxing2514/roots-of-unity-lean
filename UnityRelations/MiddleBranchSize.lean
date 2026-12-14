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

theorem scan_size {X : Fin p → Row} (S : Scan u X) :
    (∑ j, (child (S.A j) (S.B j)).card) + retiredSize S.T = retiredSize X := by
  have h (i : Fin p) : (X i).card = (S.T i).card + (S.A i).card +
      ∑ j ∈ univ.filter (fun j => S.e j = i), (S.B j).card := by
    rw [S.split i,Multiset.card_add,Multiset.card_add,Multiset.card_sum]
  simp only [retiredSize,h,child,Multiset.card_add,Multiset.card_map,sum_add_distrib]
  rw [sum_fiberwise]
  ac_rfl

variable [Fintype τ]

theorem width_retired (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α) :
    width (R S w) = ∑ t, retiredSize (S w t).T := by
  simp only [width,R,card_restore]

theorem width_eq (hp : p.Prime) (hc : p.Coprime (m*d)) (hu : ∀ i, u i ^ p = 1)
    (hi : Function.Injective u) (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α)
    (hpow : ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1) :
    (∑ j, width (Y (A₁ S) (B₁ S) j w)) + width (R S w) = width (L w) := by
  rw [width_retired]
  unfold width
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact (scan_size (S w t)).trans ((card_restore u _).symm.trans
    (congrArg Multiset.card (restore_rows hp hc hu hi (hpow t))))

omit [NeZero p] in
private theorem rows_le {E : τ → Multiset ℂ} (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (w : α) (hpow : ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1)
    (hfit : ∀ t, projected (p*m) d (L w t) ≤ E t) (u : Fin p → ℂ) (i : Fin p) :
    (∑ t, ((rows m d u (L w t) i).card : ℝ)) ≤ N m E u i := by
  rw [← bucket_N, Nat.cast_sum]
  apply sum_le_sum
  intro t _
  have ht := Multiset.card_le_card (fits hc hd (hpow t) (hfit t) u i)
  rw [projected_card] at ht
  exact_mod_cast ht

/-- A flags use the antitone weights; B flags are paid by the first
row and the retired letters of this scan. -/
theorem flags_le {E : τ → Multiset ℂ} (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (ho : Monotone (N m E u)) (ht : ∑ i, N m E u i = mass E)
    (S : ∀ w t, Scan u (rows m d u (L w t))) (w : α)
    (hpow : ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1)
    (hfit : ∀ t, projected (p*m) d (L w t) ≤ E t) :
    (∑ j, flags (A₁ S) (B₁ S) j w) ≤ 6 * (mass E : ℝ) / p + 2 * width (R S w) := by
  have hn := rows_le hc hd w hpow hfit u
  have ha : (∑ j, decay j * ∑ t, (((S w t).A j).card : ℝ)) ≤ 2 * (mass E : ℝ) / p := by
    refine le_trans (sum_le_sum fun j _ => ?_) (weight_le ho ht)
    refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum ?_) (hn j)) (by unfold decay; positivity)
    exact fun t _ => Nat.cast_le.mpr (Multiset.card_le_card (sub_A (S w t) j))
  have hb : (∑ j : Fin p, (j.val : ℝ) * ∑ t, (((S w t).B j).card : ℝ)) ≤
      (mass E : ℝ) / p + width (R S w) := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm, width_retired, Nat.cast_sum]
    have he (t : τ) : (∑ j : Fin p, (j.val : ℝ) * ((S w t).B j).card) ≤
        ((rows m d u (L w t) 0).card : ℝ) + retiredSize (S w t).T := by
      exact_mod_cast (S w t).weighted
    refine (sum_le_sum (fun t _ => he t)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add_left ((hn 0).trans (MiddleRoutes.zero_le ho ht)) _
  unfold flags A₁ B₁
  rw [← Finset.mul_sum,sum_add_distrib]
  rw [mul_div_assoc] at ha ⊢
  linarith only [ha,hb]

end Unity.MiddleBranch
end
