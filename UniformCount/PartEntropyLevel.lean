import UniformCount.PartEntropyTrial
import UniformCount.PartEntropyCut
import UniformCount.TrialPartsLevel

/-! Average the node entropy estimate over all observed prefixes. -/

namespace UniformCount.Trial
noncomputable section
open scoped Classical

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Group G]
    (R : Type) [Fintype R] (a : K) (z : S → K → G) (ρ : G →* ℂ) (acoef : K → ℂ)

/-- The expected sum of entropies of the current nodes. -/
def levelBlockEntropy (j : ℕ) : ℝ :=
  mean (Finset.univ : Finset (World R K S G (Word j))) (partitionEntropy a z ρ acoef)

theorem levelBlockEntropy_bound (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) (j : ℕ) :
    levelBlockEntropy R a z ρ acoef j ≤
      3 * (partitionCount R a z j - newEnt R (Word j) a z + partitionResEnt R a z j) +
        cutCount R a z j := by
  rw [levelBlockEntropy, partitionCount, newEnt_eq_mean, partitionResEnt_eq_mean,
    ← mean_cut_eq_cutCount, ← mean_sub, ← mean_add, ← mean_const_mul, ← mean_add]
  apply mean_mono
  intro w _
  let Q := fun p : BitDraw R K S G (Word j) => (partition a z w).res (next a p)
  have he : ent (posterior a z w) (fun p => (next a p, Q p)) =
      ent (posterior a z w) (next a) := by
    apply ent_eq_of_iff
    intro p _ q _
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (congrArg (partition a z w).res h)⟩
  have hh := partitionEntropy_bound a z ρ acoef hz w
  change partitionEntropy a z ρ acoef w ≤ 3 * (((partition a z w).parts.card : ℝ) -
      cond (posterior a z w) (next a) Q) +
      mean (posterior a z w) (fun p => (((partition a z w).cut (next a p)).card : ℝ)) at hh
  rw [cond, he, sub_sub_eq_add_sub, add_sub_right_comm] at hh
  exact hh

theorem levelBlockEntropy_le_add_cut (hz : ∀ s, ValidRow acoef (ρ ∘ z s)) (j : ℕ) :
    levelBlockEntropy R a z ρ acoef j ≤ 960 * levelK R a z j + cutCount R a z j := by
  have h := partitionCount_abs_res_le_levelK R a z j
  have hu := le_abs_self (partitionCount R a z j - newEnt R (Word j) a z)
  linarith only [h, hu, levelBlockEntropy_bound R a z ρ acoef hz j]

end
end UniformCount.Trial
