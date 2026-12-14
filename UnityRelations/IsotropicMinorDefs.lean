module

public import UnityRelations.SampledRankDefs

/-! The sampled row at an arbitrary pair of nonnegative integer indices. -/

@[expose] public section
noncomputable section

namespace Unity.IsotropicMinor
open Unity.ProgressionVariance

variable {m : ℕ} {ι : Type*}

def raw (v : ZMod m → ι → ℂ) (A B C : ZMod m) (jk : ℕ × ℕ) (ui : Fin 3 × ι) : ℂ :=
  let n := point A B C jk.1 jk.2
  if ui.1 = 0 then v n ui.2
  else if ui.1 = 1 then (jk.1 : ℂ) * v n ui.2
  else (jk.2 : ℂ) * v n ui.2

theorem raw_sample (v : ZMod m → ι → ℂ) (T : ℕ) (A B C : ZMod m)
    (jk : SampledRank.Index T) (ui : Fin 3 × ι) :
    raw v A B C (jk.1.val, jk.2.val) ui = SampledRank.sample v T A B C jk ui := rfl

end Unity.IsotropicMinor
end
