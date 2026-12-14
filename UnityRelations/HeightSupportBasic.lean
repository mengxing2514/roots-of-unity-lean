module

public import UnityRelations.HeightModuliBasic
public import UnityRelations.ProbeSupport

/-!
Projecting a normalized minimal relation to all digits above P gives a
support containing one. Every proper support cut is a proper cut of the
original positions, so the tensor estimate applies without losing a
factorial or recording an ordering of the support.
-/

@[expose] public section
noncomputable section

namespace Unity.HeightSupport
open Finset Unity.HeightModuli Unity.RoughConnected Unity.Variable
open scoped Classical

variable {H N : ℕ}

def support (P : ℕ) (z : Fin N → ℂ) : Finset ℂ :=
  univ.image (fun i => proj (n P N * m P N) (d P N) (z i))

theorem valid (P : ℕ) (hN : 1 ≤ N) {z : Fin N → ℂ} (hz : z ∈ Bounded H N) :
    ProbeSupport.Valid (n P N * m P N) (d P N) H N (support P z) := by
  let x := fun i => proj (n P N * m P N) (d P N) (z i)
  let y := fun i => proj (d P N) (n P N * m P N) (z i)
  have hr := HeightModuli.root P hN hz
  have hc := coprime_nm_d P N
  have he (i) : x i * y i = z i := proj_mul_proj hc (hr i)
  obtain ⟨hn, _, b, hb, hs, hmin⟩ := hz
  refine ⟨?_, ?_, N, le_rfl, x, y, b, rfl, fun i => proj_pow_right hc (hr i),
    fun i => (hb i).2, ?_, ?_⟩
  · let i : Fin N := ⟨N-1, by omega⟩
    refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
    rw [hn i (show N-1+1=N by omega), proj_one]
  · intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact proj_pow hc (hr i)
  · simpa only [he] using hs
  · intro T ht hne hproper
    let I := univ.filter fun i => x i ∈ T
    have hi : I.Nonempty := by
      obtain ⟨w, h⟩ := hne
      obtain ⟨i, _, rfl⟩ := mem_image.mp (ht h)
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩
    have hI : I ≠ univ := by
      intro h
      apply hproper
      refine Finset.Subset.antisymm ht ?_
      intro w hw
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact (mem_filter.mp (show i ∈ I from h.symm ▸ mem_univ _)).2
    simpa only [he] using hmin I hi hI

theorem support_bound : ∃ C : ℕ, 1 ≤ C ∧ ∀ H P N : ℕ,
    1 ≤ H → (2 * H)^C ≤ P → 1 ≤ N → ∀ W : Finset (Fin N → ℂ),
      (W : Set (Fin N → ℂ)) ⊆ Bounded H N → (W.image (support P)).card ≤ C ^ N := by
  obtain ⟨C, hC, hc⟩ := ProbeSupport.bound
  refine ⟨C, hC, ?_⟩
  intro H P N hH hP hN W hW
  apply hc H P (n P N * m P N) (d P N) N hH hP (nm_squarefree P N) (d_squarefree P N)
    (coprime_nm_d P N) (nm_range P N) (low_range P N)
  intro S hS
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hS
  exact valid P hN (hW hz)

end Unity.HeightSupport
