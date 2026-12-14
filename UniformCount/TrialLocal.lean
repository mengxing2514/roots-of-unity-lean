import UniformCount.TrialLocalRotate
import UniformCount.TrialLocalLaw
import UniformCount.TrialSwapMean

/-! The partition within a prefix node uses only the observations in that node. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C B : Type} [Fintype R] [Fintype K] [Fintype S]
  [Fintype G] [Fintype C] [Fintype B] [Mul G] (a : K) (z : S → K → G)

section Matching
variable (w : World R K S G C) (w' : World R K S G B) (c : C) (b : B)
    (hr : ∀ r, w.2 r = c ↔ w'.2 r = b)
    (hu : ∀ i, tags a w i = c ↔ tags a w' i = b)
    (he : ∀ i, tags a w i = c → shuffled a z w i = shuffled a z w' i)

include hr hu he

/-- Two nodes may use different labels. Only their source rows, slots, and
observed values in those slots need agree. -/
theorem onNode_eq_of_matching (U : Finset (R × K))
    (hU : ∀ i ∈ U, tags a w i = c) :
    onNode a z w U = onNode a z w' U := by
  apply onNode_eq_of_all_means
  intro F
  apply mean_next_eq a z w w' c b hr hu he
    (fun x => F (fun u : ↥U => x u.val))
  intro x y hxy
  exact congrArg F (funext fun u => hxy u.val (hU u.val u.property))

theorem partition_piece_eq_of_matching (i : R × K) (hi : tags a w i = c) :
    (partition a z w).piece i = (partition a z w').piece i := by
  let U := (Parts.ofFun (tags a w)).piece i
  have hiU : i ∈ U := (Parts.ofFun (tags a w)).mem_piece i
  have hU : U ∈ (Parts.ofFun (tags a w)).parts := (Parts.ofFun (tags a w)).piece_mem i
  have hUi : ∀ j ∈ U, tags a w j = c := by
    intro j hj
    rw [show U = _ from Parts.piece_ofFun (tags a w) i, hi] at hj
    exact (mem_filter.mp hj).2
  have hU' : U ∈ (Parts.ofFun (tags a w')).parts := by
    have hsame : (Parts.ofFun (tags a w')).piece i = U := by
      unfold U
      rw [Parts.piece_ofFun, Parts.piece_ofFun, hi, (hu i).mp hi]
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact (hu j).symm
    rw [← hsame]
    exact (Parts.ofFun (tags a w')).piece_mem i
  have e := (Parts.ofFun (tags a w)).piece_refine (onNode a z w) hU ⟨i, hiU⟩
  have e' := (Parts.ofFun (tags a w')).piece_refine (onNode a z w') hU' ⟨i, hiU⟩
  rw [onNode_eq_of_matching a z w w' c b hr hu he U hUi] at e
  exact e.trans e'.symm

theorem partition_mem_iff_of_matching (t : Finset (R × K))
    (ht : ∀ i ∈ t, tags a w i = c) :
    t ∈ (partition a z w).parts ↔ t ∈ (partition a z w').parts := by
  have hpiece (i : R × K) (hi : i ∈ t) :=
    partition_piece_eq_of_matching a z w w' c b hr hu he i (ht i hi)
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (partition a z w).nonempty t h
    have e := (partition a z w).piece_eq_of_mem h hi
    rw [hpiece i hi] at e
    rw [← e]
    exact (partition a z w').piece_mem i
  · intro h
    obtain ⟨i, hi⟩ := (partition a z w').nonempty t h
    have e := (partition a z w').piece_eq_of_mem h hi
    rw [← hpiece i hi] at e
    rw [← e]
    exact (partition a z w).piece_mem i

end Matching

/-- Rotations on all other prefix nodes may be replaced arbitrarily. -/
theorem partition_local (w : World R K S G C) (f : R → G) (r : R)
    (hf : ∀ s, w.2 s = w.2 r → f s = w.1.2.1 s) (t : Finset (R × K))
    (ht : ∀ i ∈ t, tags a w i = w.2 r) :
    t ∈ (partition a z (withRotations w f)).parts ↔ t ∈ (partition a z w).parts := by
  have he (i : R × K) (hi : tags a w i = w.2 r) :
      shuffled a z w i = shuffled a z (withRotations w f) i := by
    rw [shuffled_withRotations, hf _ hi]
    rfl
  exact (partition_mem_iff_of_matching a z w (withRotations w f) (w.2 r) (w.2 r)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) he t ht).symm

end UniformCount.Trial
