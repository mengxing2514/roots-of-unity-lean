module

public import UnityRelations.EntropyGainScale
public import UnityRelations.EntropyGainProfile
public import UnityRelations.RectangleEntropy

/-! Endpoints for the entropy gain and its use by the rectangle argument.
The geometric hypotheses can be supplied either on symmetric finite sets
or on submodules. Only the first moment is required as an initial bound. -/

@[expose] public section

noncomputable section

open Finset Real

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {ℓ : G → ℝ} {a : ℝ} {q : ℕ}

/-- A single gain constant for all finitely supported laws on the lattice. -/
def ForAllLaws (ℓ : G → ℝ) (q : ℕ) : Prop :=
  ∀ (S : Finset G) (p : G → ℝ), Law S p →
    gainConstant * (entropy S p - (q : ℝ) / 100 * mean S p ℓ) ≤ doubling S p

theorem gain_of_symmetric [Module.Finite ℤ G] (gg : GGMT G) (hs : Energy ℓ)
    (ctrl : ShiftControl ℓ) (ha : 0 ≤ a) (initial : SymmetricMass ℓ 1 a)
    (hq : 65536 ≤ q) (small : 2 * (1 + 2 * incrementConstant) * a ≤ Real.log (2 * (q : ℝ))) :
    ForAllLaws ℓ q := by
  intro S p h
  have hc : 0 < 2 * (1 + 2 * incrementConstant) := by linarith [incrementConstant_ge]
  exact gain gg hs (profile_of_symmetric ctrl hs ha initial) hq
    ((mul_le_mul_of_nonneg_left (rate_le ha initial) hc.le).trans small) h

theorem gain_of_origin [Module.Finite ℤ G] (gg : GGMT G) (hs : Energy ℓ)
    (ctrl : ShiftControl ℓ) (ha : 0 ≤ a) (initial : OriginMass ℓ 1 a)
    (hq : 65536 ≤ q) (small : 2 * (1 + 2 * incrementConstant) * a ≤ Real.log (2 * (q : ℝ))) :
    ForAllLaws ℓ q :=
  gain_of_symmetric gg hs ctrl ha (fun S _ => origin_to_single ctrl le_rfl initial S) hq small

/-- Insert the concrete gain on each conditional law into the existing
rectangle mechanism. The three equalities describe the conditional laws
and their average energy. -/
theorem ForAllLaws.rectangle {ι α : Type*} [DecidableEq ι]
    {H : RectangleEntropy.Entropy ι} {v : RectangleEntropy.Variables ι}
    (hg : ForAllLaws ℓ q) (I : Finset α) (p : α → ℝ)
    (S : α → Finset G) (w : α → G → ℝ) {s : ℝ}
    (hp : ∀ i ∈ I, 0 ≤ p i) (hw : ∀ i ∈ I, Law (S i) (w i))
    (hi : H.cond v.a (v.b ∪ v.c) = ∑ i ∈ I, p i * entropy (S i) (w i))
    (ho : H.cond v.w (v.b ∪ v.c) = ∑ i ∈ I, p i * diffEntropy (S i) (w i))
    (hs : s = ∑ i ∈ I, p i * mean (S i) (w i) ℓ) :
    RectangleEntropy.Gain H v gainConstant ((q : ℝ) * s / 100) := by
  refine RectangleEntropy.gain_of_fibres I p
    (fun i => entropy (S i) (w i)) (fun i => diffEntropy (S i) (w i))
    (fun i => (q : ℝ) / 100 * mean (S i) (w i) ℓ)
    hp hi ho ?_ (fun i h => hg _ _ (hw i h))
  rw [hs, div_eq_mul_inv, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => by ring

end Unity.EntropyGain
