import UniformCount.DoubleMinorCount
import UniformCount.DoubleMinorExchange

/-!
Coordinate compression and the size of every fibre of three cosets.
The parameter s and the smaller space W are chosen once for V.
-/

namespace UniformCount.DoubleMinor

open Module
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι : Type} [Fintype ι]
variable {V : Submodule 𝔽 (ι → 𝔽)} {B I J D : Finset ι}

/-- Distinct coordinate functions on W, including zero if it occurs. -/
def coordinates (W : Submodule 𝔽 (ι → 𝔽)) : Finset (W → 𝔽) :=
  Finset.univ.image (fun i x => x.val i)

theorem mem_coordinates (W : Submodule 𝔽 (ι → 𝔽)) (f : W → 𝔽) :
    f ∈ coordinates W ↔ ∃ i, (fun x : W => x.val i) = f := by
  simp only [coordinates, Finset.mem_image, Finset.mem_univ, true_and]

theorem dim_le_coordinates (W : Submodule 𝔽 (ι → 𝔽)) :
    finrank 𝔽 W ≤ (coordinates W).card := by
  have reps : ∀ f : coordinates W, ∃ i, (fun x : W => x.val i) = f.val :=
    fun f => (mem_coordinates W f.val).mp f.property
  choose r hr using reps
  have hdet : Determines W (Finset.univ.image r) := by
    intro x hx hz
    funext i
    let f : coordinates W := ⟨fun y => y.val i, (mem_coordinates W _).mpr ⟨i, rfl⟩⟩
    have he : x (r f) = x i := congrFun (hr f) ⟨x, hx⟩
    exact he.symm.trans (hz _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩))
  exact hdet.dim_le.trans (Finset.card_image_le.trans (by simp))

theorem coordinates_bound (h : Valid V B I J D)
    (hmax : ∀ I' J' D', Valid V B I' J' D' → D'.card ≤ D.card) :
    (coordinates (vanish V (I ∪ J ∪ D))).card ≤ B.card + 1 ∧
    ((coordinates (vanish V (I ∪ J ∪ D))).erase 0).card ≤ B.card := by
  let W := vanish V (I ∪ J ∪ D)
  let active := B.image (fun i (x : W) => x.val i)
  have sub : (coordinates W).erase 0 ⊆ active := by
    intro f hf
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hf
    obtain ⟨a, rfl⟩ := (mem_coordinates W f).mp hm
    rcases coordinate_reduction h hmax a with hz | ⟨i, hi, he⟩
    · exact False.elim (hn (funext (fun x => hz x.val x.property)))
    · exact Finset.mem_image.mpr ⟨i, hi, funext (fun x => (he x.val x.property).symm)⟩
  have nonzero : ((coordinates W).erase 0).card ≤ B.card :=
    (Finset.card_le_card sub).trans Finset.card_image_le
  refine ⟨?_, nonzero⟩
  change (coordinates W).card ≤ B.card + 1
  by_cases h0 : 0 ∈ coordinates W
  · rw [Finset.card_erase_of_mem h0] at nonzero
    omega
  · rw [Finset.erase_eq_of_notMem h0] at nonzero
    exact nonzero.trans (Nat.le_succ _)

/-- The two disjoint minors give a simultaneous dimension and fibre estimate. -/
theorem double_minor (V : Submodule 𝔽 (ι → 𝔽)) :
    ∃ (s : ℕ) (W : Submodule 𝔽 (ι → 𝔽)),
      W ≤ V ∧ finrank 𝔽 V ≤ finrank 𝔽 W + 3 * s ∧
      (coordinates W).card ≤ finrank 𝔽 V + 1 ∧
      ((coordinates W).erase 0).card ≤ finrank 𝔽 V ∧
      ∀ a b c : ι → 𝔽, (Nat.card (Fibre V a b c) : ℝ) ≤
        (2 : ℝ) ^ (2 * finrank 𝔽 V) * (3 / 4) ^ s := by
  obtain ⟨B, hB, hdim⟩ := exists_basis_slots V
  obtain ⟨I, J, D, h, hmax⟩ := exists_maximal hB
  obtain ⟨full, nz⟩ := coordinates_bound h hmax
  rw [← hdim]
  refine ⟨D.card, vanish V (I ∪ J ∪ D), inf_le_left, ?_, full, nz, fibre_bound hB h⟩
  rw [hdim]
  apply (vanish_dim V (I ∪ J ∪ D)).trans
  apply Nat.add_le_add_left
  have h₀ := Finset.card_union_le I J
  have h₁ := Finset.card_union_le (I ∪ J) D
  rw [h.left_card, h.right_card] at h₀
  omega

end

end UniformCount.DoubleMinor
