module

public import UnityRelations.MomentInductionCore
public import UnityRelations.MergedAxesMass
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-! Parameter retained while adjoining distinct odd prime axes.
The head of the list is the last prime adjoined. -/
namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.MergedAxes
noncomputable section

def cut (M : Moments) (t : ℝ) : List ℕ → ℝ
  | [] => t/2
  | p :: B => cut M t B / (1 + M.E B p)

variable {M : Moments} {t θ A : ℝ} {B : List ℕ}

theorem cut_pos (M : Moments) (ht : 0 < t) (B : List ℕ) : 0 < cut M t B := by
  induction B with
  | nil => rw [cut]; positivity
  | cons p B ih =>
    rw [cut]
    exact div_pos ih (by linarith only [M.nonneg B p])

theorem cut_le_half (M : Moments) (ht : 0 < t) (B : List ℕ) : cut M t B ≤ t/2 := by
  induction B with
  | nil => rw [cut]
  | cons p B ih =>
    rw [cut]
    exact (div_le_self (cut_pos M ht B).le (le_add_of_nonneg_right (M.nonneg B p))).trans ih

theorem prime_allowed (a : ℝ) (hd : B.Nodup) (hp : ∀ p ∈ B, p.Prime ∧ 3 ≤ p) :
    Allowed a B := ⟨B,hd,hp,.refl⟩

/-- One further prime makes the error bound available also for the
entire list, including its last adjoined axis. -/
theorem prime_eta (hm : Conclusion M θ A) (hd : B.Nodup)
    (hp : ∀ p ∈ B, p.Prime ∧ 3 ≤ p) : eta A B ≤ 1 := by
  obtain ⟨p,hp₀,hp₁⟩ := Nat.exists_infinite_primes (peak B + 3)
  have hnot : p ∉ B := fun h => by have := le_peak h; omega
  have hallowed : Allowed (fraction θ) (p :: B) := by
    refine prime_allowed _ (List.nodup_cons.mpr ⟨hnot,hd⟩) ?_
    exact List.forall_mem_cons.mpr ⟨⟨hp₁,by omega⟩,hp⟩
  exact (hm B p hallowed (by omega)).2.1

/-- The sum eta pays for every division by one plus the moment. -/
theorem cut_eta (ht : 0 < t) (hA : 0 ≤ A) (hm : Conclusion M θ A)
    (hs : B.Pairwise (· ≥ ·)) (hd : B.Nodup) (hp : ∀ p ∈ B, p.Prime ∧ 3 ≤ p) :
    t/2 * Real.exp (-eta A B) ≤ cut M t B := by
  induction B with
  | nil => simp [cut,eta]
  | cons p B ih =>
    obtain ⟨hmax,hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hprime,hp'⟩ := List.forall_mem_cons.mp hp
    have hle : peak B ≤ p := peak_le_of_forall (by have := hprime.2; omega) hmax
    have hfast := (hm B p (prime_allowed _ hd hp) hle).2.2
    have he : 1 + M.E B p ≤ Real.exp (Real.exp (-A*p/20)) := by
      have hu : fast A p ≤ Real.exp (-A*p/20) :=
        Real.exp_le_exp.mpr (by linarith only [mul_nonneg hA (Nat.cast_nonneg p : (0:ℝ) ≤ _)])
      linarith only [hfast,hu,Real.add_one_le_exp (Real.exp (-A*p/20))]
    rw [cut,eta_cons,neg_add,Real.exp_add,Real.exp_neg (Real.exp _),← mul_assoc,← div_eq_mul_inv]
    exact div_le_div₀ (cut_pos M ht B).le (ih hs' (List.nodup_cons.mp hd).2 hp')
      (by linarith only [M.nonneg B p]) he

/-- A positive lower bound independent of the number and sizes of primes. -/
theorem cut_lower (ht : 0 < t) (hA : 0 ≤ A) (hm : Conclusion M θ A)
    (hs : B.Pairwise (· ≥ ·)) (hd : B.Nodup) (hp : ∀ p ∈ B, p.Prime ∧ 3 ≤ p) :
    t/2 * Real.exp (-1) ≤ cut M t B := by
  refine le_trans ?_ (cut_eta ht hA hm hs hd hp)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (prime_eta hm hd hp))) (by positivity)

end
end Unity.MomentInduction
