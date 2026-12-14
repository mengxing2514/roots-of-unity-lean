import UniformCount.LocalPFRFibre
import UniformCount.LocalPFRParts

/-! The deterministic partition of a single node, with an absolute loss of 320. -/

open Module Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

open DoubleMinor

local notation "𝔽" => ZMod 2

/-- The entropy increase under addition of an independent copy. -/
def doubling {Ω G : Type} [Add G] (s : Finset Ω) (x : Ω → G) : ℝ :=
  ent (s ×ˢ s) (fun w => x w.1 + x w.2) - ent s x

/-- Combine the bounds before estimating the individual quotient entropy costs.
The term 4q cancels when the PFR inequality is used twice. -/
private theorem combine {b d w r q u a x y δ : ℝ}
    (hδ : 2 * q + b - x ≤ 10 * δ)
    (hq : q ≤ 10 * δ) (habs : |x - b| ≤ 10 * δ)
    (hy : y ≤ 2 * x) (hd : y - 4 * q ≤ 2 * b - 2/5 * d)
    (hw : b ≤ w + 3 * d) (hr : w ≤ r) (hr' : r ≤ b + u)
    (hu : u ≤ q + b - w) (ha : a ≤ u) :
    a ≤ 160 * (δ + (2 * x - y)) ∧
      |r - x| + a ≤ 320 * (δ + (2 * x - y)) := by
  have hdim : d ≤ 50 * (δ + (2 * x - y)) := by linarith only [hd, hy, hδ]
  constructor
  · linarith only [ha, hu, hw, hdim, hq, hy]
  · have hxb := (abs_le.mp habs).2
    rw [← le_sub_iff_add_le, abs_le]
    constructor
    · linarith only [hr, ha, hu, hw, hdim, hxb, hq, hy]
    · have hδ0 : 0 ≤ δ := by linarith only [abs_nonneg (x - b), habs]
      linarith only [hr', ha, hu, hw, hdim, hδ, hy, hδ0]

variable {Ω ι R : Type} [Fintype ι] [Fintype R] {s : Finset Ω} (row : Ω → ι → R)

/-- The local error term is self doubling plus the mutual information of two masks. -/
def K (s : Finset Ω) : ℝ :=
  doubling (sample R s) (X row) +
    (2 * ent (sample R s) (X row) - ent (sample R s) (XY row))

/-- The single-node partition estimate, with both masks in the sample. -/
theorem exists_parts (hs : s.Nonempty) :
    ∃ P : Parts ι,
      ent (sample R s) (fun w => P.res (X row w)) ≤ 160 * K row s ∧
      |(P.parts.card : ℝ) - ent (sample R s) (X row)| +
        ent (sample R s) (fun w => P.res (X row w)) ≤ 320 * K row s := by
  let S := sample R s
  obtain ⟨V, hh, hq, hb⟩ := local_pfr_strong (sample_nonempty R hs) (X row)
  let Q := fun w => V.mkQ (X row w)
  have hpair : ent S (fun w => (X row w, Q w)) = ent S (X row) :=
    ent_comp_eq_of_injective S (X row) (fun x => (x, V.mkQ x))
      (fun _ _ he => congrArg Prod.fst he)
  have hpfr : 2 * ent S Q + (finrank 𝔽 V : ℝ) - ent S (X row) ≤
      10 * doubling S (X row) := by
    change ent S Q + (finrank 𝔽 V : ℝ) - cond S (X row) Q ≤
      10 * doubling S (X row) at hh
    rw [cond, hpair] at hh
    linarith only [hh]
  obtain ⟨d, W, hwv, hw, -, hcard, hf⟩ := double_minor V
  have hd := (cond_XY_ge row V s).trans (cond_XY_le row V hs hf)
  have hwr : finrank 𝔽 W ≤ (coordParts W).parts.card := by
    rw [card_coordParts]
    exact dim_le_coordinates W
  refine ⟨coordParts W, ?_⟩
  exact combine (b := (finrank 𝔽 V : ℝ)) (w := (finrank 𝔽 W : ℝ)) (d := (d : ℝ))
    hpfr hq hb (ent_XY_le row s) hd (by exact_mod_cast hw) (by exact_mod_cast hwr)
    (card_coordParts_le row W hs hcard) (ent_mkQ_le S (X row) hwv)
    (ent_res_le W S (X row))

end
end UniformCount.LocalPFR
