import UniformCount.TrialLocal
import UniformCount.RootModelBase

/-! A common rotation on one node is enough. The other nodes are unrestricted. -/

noncomputable section

namespace UniformCount.Trial

variable {R K S G C B : Type} [Fintype R] [Fintype K] [Fintype S]
  [Fintype G] [Fintype C] [Fintype B] [Group G] (a : K) (z : S → K → G)

/-- Node labels, and even their alphabets, can differ. Observations within
the corresponding nodes may differ by a common left multiplier. -/
theorem partition_mem_iff_of_scaled (w : World R K S G C) (w' : World R K S G B)
    (c : C) (b : B) (g : G)
    (hr : ∀ r, w.2 r = c ↔ w'.2 r = b)
    (hu : ∀ i, tags a w i = c ↔ tags a w' i = b)
    (he : ∀ i, tags a w i = c → shuffled a z w' i = g * shuffled a z w i)
    (t : Finset (R × K)) (ht : ∀ i ∈ t, tags a w i = c) :
    t ∈ (partition a z w).parts ↔ t ∈ (partition a z w').parts := by
  rw [← partition_rotate a z w g]
  exact partition_mem_iff_of_matching a z (withRotations w (fun r => g * w.1.2.1 r)) w'
    c b hr hu (fun i hi => (shuffled_rotateWorld a z w g i).trans (he i hi).symm) t ht

theorem partition_rotate_local (w : World R K S G C) (f : R → G) (r : R) (g : G)
    (hf : ∀ s, w.2 s = w.2 r → f s = g * w.1.2.1 s) (t : Finset (R × K))
    (ht : ∀ i ∈ t, tags a w i = w.2 r) :
    t ∈ (partition a z (withRotations w f)).parts ↔ t ∈ (partition a z w).parts := by
  have he (i : R × K) (hi : tags a w i = w.2 r) :
      shuffled a z (withRotations w f) i = g * shuffled a z w i := by
    rw [shuffled_withRotations, hf _ hi]
    exact mul_assoc _ _ _
  exact (partition_mem_iff_of_scaled a z w (withRotations w f) (w.2 r) (w.2 r) g
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) he t ht).symm

/-- A block inside one actual source row is in the node of that row. -/
theorem partition_rotate_local_on_row (w : World R K S G C) (f : R → G) (r : R) (g : G)
    (hf : ∀ s, w.2 s = w.2 r → f s = g * w.1.2.1 s) (t : Finset (R × K))
    (ht : t ⊆ rowSlots a w r) :
    t ∈ (partition a z (withRotations w f)).parts ↔ t ∈ (partition a z w).parts := by
  apply partition_rotate_local a z w f r g hf t
  intro i hi
  exact congrArg w.2 (mem_rowSlots.mp (ht hi))

end UniformCount.Trial
