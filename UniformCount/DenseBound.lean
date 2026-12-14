import UniformCount.DenseStep
import UniformCount.DenseInduction

/-! Explicit dissociated sets in the finite groups of all complex roots. -/
noncomputable section
namespace UniformCount.Dense

theorem dense_roots (m : ℕ) (hm : 0 < m) : DenseAt m (2^26) :=
  lift_all (dense_products root_step) m hm

theorem dense_root_groups (m : ℕ) [NeZero m] :
    ∃ S : Finset (rootsOfUnity m ℂ), m ≤ S.card * 2^26 ∧
      IndependentSums S (fun z => (z.val : ℂ)) :=
  (dense_roots m (NeZero.pos m)).to_roots

end UniformCount.Dense
