import UniformCount.Score
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Basic facts about the finite group of complex roots of unity. -/

namespace UniformCount

noncomputable section

/-- Regard an element of the group of complex m-th roots as a complex number. -/
def rootHom (m : ℕ) : rootsOfUnity m ℂ →* ℂ :=
  (Units.coeHom ℂ).comp (rootsOfUnity m ℂ).subtype

theorem rootHom_injective (m : ℕ) : Function.Injective (rootHom m) :=
  rootsOfUnity.coe_injective

theorem rootHom_ne_zero (m : ℕ) (g : rootsOfUnity m ℂ) : rootHom m g ≠ 0 :=
  g.val.ne_zero

theorem rootHom_pow {m : ℕ} (x : rootsOfUnity m ℂ) : rootHom m x ^ m = 1 :=
  (mem_rootsOfUnity' m x.val).mp x.property

theorem mem_range_rootHom_iff {m : ℕ} [NeZero m] {z : ℂ} :
    z ∈ Set.range (rootHom m) ↔ z ^ m = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact rootHom_pow x
  · intro hz
    exact ⟨rootsOfUnity.mkOfPowEq z hz, rootsOfUnity.coe_mkOfPowEq hz⟩

scoped instance instFintypeRoots (m : ℕ) [NeZero m] : Fintype (rootsOfUnity m ℂ) :=
  Fintype.ofFinite _

theorem card_roots (m : ℕ) [NeZero m] : Fintype.card (rootsOfUnity m ℂ) = m := by
  rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]

end

end UniformCount
