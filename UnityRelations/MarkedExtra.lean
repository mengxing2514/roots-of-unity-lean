module

public import UnityRelations.MarkedStep
public import UnityRelations.MarkedAdditional

@[expose] public section

/-! Joining the six extra families at seven, separating their images
by the squared norm of a recovered row sum. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Polynomial Finset
open scoped Classical

variable {n : ℕ}

def allExtra (D : Frame n 6) (E : Fin 6 → Extra n) : Finset (Multiset ℂ) :=
  univ.biUnion fun i => extraWords D (E i)

theorem extra_disjoint (D : Frame n 6) (F : Family n) (E : Fin 6 → Extra n)
    (hne : ∀ i, Complex.normSq (E i).β ≠ 1) :
    Disjoint (expand D F).words (allExtra D E) := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
  have hnorm := extra_normSq D hi
  rcases mem_union.mp hs with hs | hs
  · rw [signature_old D (F.good s hs).1, Complex.normSq_zero] at hnorm
    exact extra_nonzero (E i) (Complex.normSq_eq_zero.mp hnorm.symm)
  · exact hne i (hnorm.symm.trans (ordinary_normSq D hs))

theorem weight_allExtra (D : Frame n 6) (E : Fin 6 → Extra n)
    (hinj : Function.Injective (fun i => Complex.normSq (E i).β)) :
    weight (allExtra D E) =
      ∑ i, bonus (weight (E i).words) (weight (blocked (E i).words)) := by
  have hdis : (Set.univ : Set (Fin 6)).PairwiseDisjoint (fun i => extraWords D (E i)) := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro s hi hj
    exact hne (hinj ((extra_normSq D hi).symm.trans (extra_normSq D hj)))
  unfold weight allExtra
  rw [sum_biUnion (show (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
    (fun i => extraWords D (E i)) from by simpa only [coe_univ] using hdis)]
  exact sum_congr rfl fun i _ => weight_extraWords D (E i)

/-- The same row decomposition must be used for all seven families. -/
def expandExtra (D : Frame n 6) (F : Family n) (E : Fin 6 → Extra n) : Family (n * 7) where
  words := (expand D F).words ∪ allExtra D E
  single := mem_union_left _ (expand D F).single
  good := by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · exact (expand D F).good _ hs
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hi
      exact extra_good D hc

theorem poly_expandExtra (D : Frame n 6) (F : Family n) (E : Fin 6 → Extra n)
    (hinj : Function.Injective (fun i => Complex.normSq (E i).β))
    (hne : ∀ i, Complex.normSq (E i).β ≠ 1) :
    poly (expandExtra D F E) = update (poly F) 6 +
      ∑ i, bonus (weight (E i).words) (weight (blocked (E i).words)) := by
  rw [← weight_allExtra D E hinj, ← poly_expand D F]
  exact sum_union (extra_disjoint D F E hne)

/-- The seven row construction, starting with roots of order dividing 30. -/
def stepExtra (F : Family 30) (E : Fin 6 → Extra 30)
    (_hinj : Function.Injective (fun i => Complex.normSq (E i).β))
    (_hne : ∀ i, Complex.normSq (E i).β ≠ 1) : Family 210 :=
  expandExtra (frame (n := 30) (d := 6) (by decide) ⟨15, rfl⟩ (by decide) (by decide)) F E

theorem poly_stepExtra (F : Family 30) (E : Fin 6 → Extra 30)
    (hinj : Function.Injective (fun i => Complex.normSq (E i).β))
    (hne : ∀ i, Complex.normSq (E i).β ≠ 1) :
    poly (stepExtra F E hinj hne) = update (poly F) 6 +
      ∑ i, bonus (weight (E i).words) (weight (blocked (E i).words)) :=
  poly_expandExtra _ F E hinj hne

end Unity.Marked
end
