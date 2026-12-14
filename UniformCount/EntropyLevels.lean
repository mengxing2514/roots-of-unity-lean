import UniformCount.Trial
import UniformCount.FiniteEntropyCode
import UniformCount.LocalPFRSingle
import UniformCount.MeanCellVariance

/-! Splitting off the last bit and accounting for the entropy of every level. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial
open LocalPFR

variable {R K S G C D : Type}

/-- Separate the last symbol from a word, keeping the original order. -/
def wordSuccEquiv (j : ℕ) : Word (j+1) ≃ Word j × Bit :=
  (Fin.snocEquiv (n := j) (fun _ => Bit)).symm.trans (Equiv.prodComm _ _)

@[simp] theorem wordSuccEquiv_apply (j : ℕ) (x : Word (j+1)) :
    wordSuccEquiv j x = (fun i => x i.castSucc, x (Fin.last j)) := rfl

/-- Relabel the row prefixes via any equivalence. -/
def relabelEquiv (R K S G : Type) (e : C ≃ D) :
    World R K S G C ≃ World R K S G D :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl R) e)

def extendEquiv (R K S G C : Type) :
    World R K S G C × (R → Bit) ≃ World R K S G (C × Bit) where
  toFun := extend
  invFun w := ((w.1, fun r => (w.2 r).1), fun r => (w.2 r).2)
  left_inv _ := rfl
  right_inv _ := rfl

def worldSuccEquiv (R K S G : Type) (j : ℕ) :
    World R K S G (Word j) × (R → Bit) ≃ World R K S G (Word (j+1)) :=
  (extendEquiv R K S G (Word j)).trans (relabelEquiv R K S G (wordSuccEquiv j).symm)

@[simp] theorem worldSuccEquiv_apply (j : ℕ) (p : World R K S G (Word j) × (R → Bit)) :
    worldSuccEquiv R K S G j p =
      (p.1.1, fun r => (wordSuccEquiv j).symm (p.1.2 r, p.2 r)) := rfl

/-- Observing all the data at level j+1 is equivalent to observing level
j together with the next expanded bit. -/
theorem obs_succ_iff [Mul G] (a : K) (z : S → K → G) (j : ℕ)
    (p q : World R K S G (Word j) × (R → Bit)) :
    obs a z (worldSuccEquiv R K S G j p) = obs a z (worldSuccEquiv R K S G j q) ↔
      (next a p, obs a z p.1) = (next a q, obs a z q.1) := by
  change (shuffled a z p.1, fun i => (wordSuccEquiv j).symm (tags a p.1 i, next a p i)) =
    (shuffled a z q.1, fun i => (wordSuccEquiv j).symm (tags a q.1 i, next a q i)) ↔ _
  simp only [obs, Prod.mk.injEq, funext_iff, Equiv.apply_eq_iff_eq, forall_and]
  tauto

theorem ent_univ_equiv {Ω Γ α : Type} [Fintype Ω] [Fintype Γ]
    (e : Ω ≃ Γ) (f : Γ → α) :
    ent univ (fun x => f (e x)) = ent univ f :=
  ent_equiv e (by simp) f

theorem ent_univ_fst {Ω Γ α : Type} [Fintype Ω] [Fintype Γ] [Nonempty Γ] (f : Ω → α) :
    ent (univ : Finset (Ω × Γ)) (fun p => f p.1) = ent univ f := by
  rw [← univ_product_univ]
  exact ent_prod_fst univ_nonempty f

variable [Fintype K] [Fintype S] [Fintype G] [Mul G]

theorem obs_ent_succ (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    ent (univ : Finset (World R K S G (Word (j+1)))) (obs a z) =
      ent (univ : Finset (World R K S G (Word j))) (obs a z) + newEnt R (Word j) a z := by
  rw [← ent_univ_equiv (worldSuccEquiv R K S G j) (obs a z),
      ent_eq_of_iff (fun p _ q _ => obs_succ_iff a z j p q), ent_pair, ent_univ_fst]
  rfl

theorem obs_ent_eq_sum (R : Type) [Fintype R] (a : K) (z : S → K → G) (J : ℕ) :
    ent (univ : Finset (World R K S G (Word J))) (obs a z) =
      ent (univ : Finset (World R K S G (Word 0))) (shuffled a z) +
      ∑ j ∈ range J, newEnt R (Word j) a z := by
  induction J with
  | zero =>
    rw [range_zero, sum_empty, add_zero]
    refine ent_eq_of_iff fun w _ v _ => ?_
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (Subsingleton.elim _ _)⟩
  | succ j ih =>
    rw [obs_ent_succ, ih, sum_range_succ, add_assoc]

theorem slotCount_pos (R K : Type) [Fintype R] [Fintype K] [Nonempty R] [Nonempty K] :
    0 < slotCount R K := by
  unfold slotCount
  positivity

theorem newEnt_eq_rate (R : Type) [Fintype R] [Nonempty R] (a : K) (z : S → K → G) (j : ℕ) :
    newEnt R (Word j) a z = (Fintype.card R : ℝ) + slotCount R K * rate R a z j := by
  let _ : Nonempty K := ⟨a⟩
  rw [rate, mul_div_cancel₀ _ (slotCount_pos R K).ne']
  ring

theorem obs_ent_eq_rates (R : Type) [Fintype R] [Nonempty R] (a : K) (z : S → K → G) (J : ℕ) :
    ent (univ : Finset (World R K S G (Word J))) (obs a z) =
      ent (univ : Finset (World R K S G (Word 0))) (shuffled a z) +
      (J : ℝ) * Fintype.card R + slotCount R K * ∑ j ∈ range J, rate R a z j := by
  rw [obs_ent_eq_sum]
  simp_rw [newEnt_eq_rate R a z]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, add_assoc]

end UniformCount.Trial
