import UniformCount.TrialParts

/-! Changing all rotations by a common multiplier preserves the inferred partition. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type}

/-- Replace only the vector of independent row rotations. -/
def withRotations (w : World R K S G C) (f : R → G) : World R K S G C :=
  ((w.1.1, f, w.1.2.2), w.2)

@[simp] theorem withRotations_self (w : World R K S G C) :
    withRotations w w.1.2.1 = w := rfl

@[simp] theorem withRotations_twice (w : World R K S G C) (f g : R → G) :
    withRotations (withRotations w f) g = withRotations w g := rfl

@[simp] theorem src_withRotations (a : K) (w : World R K S G C) (f : R → G) :
    src a (withRotations w f) = src a w := rfl

@[simp] theorem tags_withRotations (a : K) (w : World R K S G C) (f : R → G) :
    tags a (withRotations w f) = tags a w := rfl

theorem shuffled_withRotations [Mul G] (a : K) (z : S → K → G)
    (w : World R K S G C) (f : R → G) (i : R × K) :
    shuffled a z (withRotations w f) i = f (src a w i) * z (w.1.1 (src a w i)) i.2 := rfl

variable [Group G] (a : K) (z : S → K → G)

/-- The map is invertible on the whole sample space, including hidden rows. -/
def rotateWorld (g : G) : World R K S G C ≃ World R K S G C where
  toFun w := withRotations w (fun r => g * w.1.2.1 r)
  invFun w := withRotations w (fun r => g⁻¹ * w.1.2.1 r)
  left_inv w := by simp [withRotations]
  right_inv w := by simp [withRotations]

theorem shuffled_rotateWorld (w : World R K S G C) (g : G) (i : R × K) :
    shuffled a z (rotateWorld g w) i = g * shuffled a z w i :=
  mul_assoc g _ _

theorem obs_rotateWorld_iff (v w : World R K S G C) (g : G) :
    obs a z v = obs a z w ↔ obs a z (rotateWorld g v) = obs a z (rotateWorld g w) := by
  simp only [obs, Prod.mk.injEq]
  refine and_congr ?_ Iff.rfl
  rw [funext_iff, funext_iff]
  exact forall_congr' fun i => by rw [shuffled_rotateWorld, shuffled_rotateWorld, mul_right_inj]

variable [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]

theorem mem_prior_rotateWorld_iff (v w : World R K S G C) (g : G) :
    v ∈ prior a z w ↔ rotateWorld g v ∈ prior a z (rotateWorld g w) := by
  simp only [prior, mem_cell, mem_univ, true_and]
  exact obs_rotateWorld_iff a z v w g

theorem onNode_rotate (w : World R K S G C) (g : G) (U : Finset (R × K)) :
    onNode a z (rotateWorld g w) U = onNode a z w U := by
  symm
  unfold onNode
  apply LocalPFR.chooseParts_equiv
    (Equiv.prodCongr (rotateWorld g) (Equiv.refl (R → Bit)))
  · intro p
    rw [LocalPFR.mem_single, LocalPFR.mem_single]
    exact mem_prior_rotateWorld_iff a z p.1 w g
  · intro p _
    rfl

theorem partition_rotate (w : World R K S G C) (g : G) :
    partition a z (withRotations w (fun r => g * w.1.2.1 r)) = partition a z w := by
  change partition a z (rotateWorld g w) = partition a z w
  unfold partition
  rw [funext (onNode_rotate a z w g)]
  rfl

end UniformCount.Trial
