import UniformCount.Roots

/-!
Rows of m-th roots and the unique representation of a row as a normalized
solution times its final entry. All rows share the same coefficient vector.
-/

namespace UniformCount

noncomputable section

/-- Vanishing of the total weighted sum and minimality of its support. -/
def ValidRow {ι : Type} [Fintype ι] (a z : ι → ℂ) : Prop :=
  (∑ i, a i * z i) = 0 ∧ ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ →
    (∑ i ∈ I, a i * z i) ≠ 0

theorem ValidRow.scale {ι : Type} [Fintype ι] {a z : ι → ℂ} (hz : ValidRow a z)
    {c : ℂ} (hc : c ≠ 0) : ValidRow a (fun i => c * z i) := by
  have hsum (I : Finset ι) :
      (∑ i ∈ I, a i * (c * z i)) = c * (∑ i ∈ I, a i * z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  constructor
  · rw [hsum, hz.1, mul_zero]
  · intro I hI hne
    rw [hsum]
    exact mul_ne_zero hc (hz.2 I hI hne)

variable {n : ℕ} (a : Fin (n+1) → ℂ) (m : ℕ)

/-- Ordered rows in the m-th roots, with no normalization. -/
abbrev RootRow :=
  { z : Fin (n+1) → rootsOfUnity m ℂ // ValidRow a (rootHom m ∘ z) }

/-- Ordered solutions in the m-th roots, with final coordinate one. -/
abbrev RootSolution :=
  { z : Fin (n+1) → rootsOfUnity m ℂ //
    z (Fin.last n) = 1 ∧ ValidRow a (rootHom m ∘ z) }

scoped instance instFintypeRootRow [NeZero m] : Fintype (RootRow a m) :=
  Fintype.ofFinite _

scoped instance instFintypeRootSolution [NeZero m] : Fintype (RootSolution a m) :=
  Fintype.ofFinite _

theorem validRootRow_mul {z : Fin (n+1) → rootsOfUnity m ℂ}
    (hz : ValidRow a (rootHom m ∘ z)) (g : rootsOfUnity m ℂ) :
    ValidRow a (rootHom m ∘ fun i => g * z i) := by
  simpa only [Function.comp_def, map_mul] using hz.scale (rootHom_ne_zero m g)

/-- A row is obtained by multiplying a normalized solution by its last entry. -/
def rotateEquiv : (RootSolution a m × rootsOfUnity m ℂ) ≃ RootRow a m where
  toFun p := ⟨fun i => p.2 * p.1.val i, validRootRow_mul a m p.1.property.2 p.2⟩
  invFun z :=
    (⟨fun i => (z.val (Fin.last n))⁻¹ * z.val i, inv_mul_cancel _,
      validRootRow_mul a m z.property _⟩, z.val (Fin.last n))
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change (p.2 * p.1.val (Fin.last n))⁻¹ * (p.2 * p.1.val i) = p.1.val i
      rw [p.1.property.1, mul_one, inv_mul_cancel_left]
    · change p.2 * p.1.val (Fin.last n) = p.2
      rw [p.1.property.1, mul_one]
  right_inv z := by
    apply Subtype.ext
    funext i
    exact mul_inv_cancel_left _ _

theorem rotateEquiv_apply (p : RootSolution a m × rootsOfUnity m ℂ) (i : Fin (n+1)) :
    (rotateEquiv a m p).val i = p.2 * p.1.val i := rfl

theorem rotateEquiv_last (p : RootSolution a m × rootsOfUnity m ℂ) :
    (rotateEquiv a m p).val (Fin.last n) = p.2 := by
  rw [rotateEquiv_apply, p.1.property.1, mul_one]

theorem rotatedRow_injective : Function.Injective
    (fun p : RootSolution a m × rootsOfUnity m ℂ => fun i => p.2 * p.1.val i) := by
  intro p q h
  exact (rotateEquiv a m).injective (Subtype.ext h)

theorem rotatedComplexRow_injective : Function.Injective
    (fun p : RootSolution a m × rootsOfUnity m ℂ =>
      fun i => rootHom m p.2 * rootHom m (p.1.val i)) := by
  intro p q h
  apply rotatedRow_injective a m
  funext i
  apply rootHom_injective m
  rw [map_mul, map_mul]
  exact congrFun h i

theorem card_rootRow [NeZero m] :
    Fintype.card (RootRow a m) = m * Fintype.card (RootSolution a m) := by
  rw [← Fintype.card_congr (rotateEquiv a m), Fintype.card_prod, card_roots, Nat.mul_comm]

/-- Dropping the prescribed last coordinate loses no information. -/
def rootSolutionPrefix : RootSolution a m ↪ (Fin n → rootsOfUnity m ℂ) where
  toFun z i := z.val i.castSucc
  inj' := by
    intro z w h
    apply Subtype.ext
    funext i
    exact Fin.lastCases (motive := fun j => z.val j = w.val j)
      (z.property.1.trans w.property.1.symm) (fun j => congrFun h j) i

theorem card_rootSolution_le_pow [NeZero m] :
    Fintype.card (RootSolution a m) ≤ m ^ n := by
  have h := Fintype.card_le_of_embedding (rootSolutionPrefix a m)
  rwa [Fintype.card_fun, Fintype.card_fin, card_roots] at h

end

end UniformCount
