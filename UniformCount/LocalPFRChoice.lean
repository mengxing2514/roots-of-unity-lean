import UniformCount.LocalPFRSingle

/-! A single tie rule for every node with the same slot type. -/

open Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

local notation "𝔽" => ZMod 2

variable {ι : Type} [Fintype ι]

private def cost (h : ℝ) (q : Parts ι → ℝ) (P : Parts ι) : ℝ :=
  max (2 * q P) (|(P.parts.card : ℝ) - h| + q P)

private theorem exists_min_cost (h : ℝ) (q : Parts ι → ℝ) :
    ∃ P : Parts ι, ∀ T, cost h q P ≤ cost h q T := by
  have hinj : Function.Injective (Parts.parts : Parts ι → Finset (Finset ι)) := by
    intro P T he
    cases P
    cases T
    congr
  let _ : Finite (Parts ι) := Finite.of_injective _ hinj
  let _ : Fintype (Parts ι) := Fintype.ofFinite _
  have hne : (univ : Finset (Parts ι)).Nonempty := ⟨Parts.ofFun id, mem_univ _⟩
  obtain ⟨P, -, hp⟩ := Finset.exists_min_image univ (cost h q) hne
  exact ⟨P, fun T => hp T (mem_univ _)⟩

/-- Only the first mask's marginal law enters the choice. -/
def canonical (h : ℝ) (q : Parts ι → ℝ) : Parts ι :=
  Classical.choose (exists_min_cost h q)

theorem canonical_spec (h : ℝ) (q : Parts ι → ℝ) (k : ℝ)
    (hex : ∃ P : Parts ι, q P ≤ 160 * k ∧ |(P.parts.card : ℝ) - h| + q P ≤ 320 * k) :
    q (canonical h q) ≤ 160 * k ∧
    |((canonical h q).parts.card : ℝ) - h| + q (canonical h q) ≤ 320 * k := by
  obtain ⟨P, hq, hp⟩ := hex
  have hmin : cost h q (canonical h q) ≤ cost h q P :=
    Classical.choose_spec (exists_min_cost h q) P
  have hc : cost h q (canonical h q) ≤ 320 * k :=
    hmin.trans (max_le (by linarith only [hq]) hp)
  exact ⟨by linarith only [(max_le_iff.mp hc).1], (max_le_iff.mp hc).2⟩

variable {Ω Γ R : Type}

/-- Select the partition from the marginal law of any finite observation. -/
def chooseParts (s : Finset Ω) (x : Ω → ι → 𝔽) : Parts ι :=
  canonical (ent s x) (fun P => ent s (fun w => P.res (x w)))

theorem chooseParts_congr {s : Finset Ω} {t : Finset Γ} {x : Ω → ι → 𝔽} {y : Γ → ι → 𝔽}
    (hx : ent s x = ent t y)
    (hq : ∀ P : Parts ι, ent s (fun w => P.res (x w)) = ent t (fun w => P.res (y w))) :
    chooseParts s x = chooseParts t y := by
  unfold chooseParts
  rw [hx, funext hq]

theorem chooseParts_equiv {s : Finset Ω} {t : Finset Γ} (e : Ω ≃ Γ)
    (hm : ∀ w, w ∈ s ↔ e w ∈ t) {x : Ω → ι → 𝔽} {y : Γ → ι → 𝔽}
    (he : ∀ w ∈ s, x w = y (e w)) : chooseParts s x = chooseParts t y := by
  apply chooseParts_congr
  · exact (ent_congr he).trans (ent_equiv e hm y)
  · intro P
    exact (ent_congr (fun w hw => congrArg P.res (he w hw))).trans
      (ent_equiv e hm (fun w => P.res (y w)))

variable [Fintype R] (row : Ω → ι → R) {s : Finset Ω}

theorem chooseParts_spec (hs : s.Nonempty) :
    let P := chooseParts (single R s) (mask row)
    ent (single R s) (fun w => P.res (mask row w)) ≤ 160 * singleK row s ∧
    |(P.parts.card : ℝ) - ent (single R s) (mask row)| +
      ent (single R s) (fun w => P.res (mask row w)) ≤ 320 * singleK row s :=
  canonical_spec (ent (single R s) (mask row))
    (fun P => ent (single R s) (fun w => P.res (mask row w)))
    (singleK row s) (exists_parts_single row hs)

theorem chooseParts_double_spec (hs : s.Nonempty) :
    let P := chooseParts (sample R s) (X row)
    ent (sample R s) (fun w => P.res (X row w)) ≤ 160 * K row s ∧
    |(P.parts.card : ℝ) - ent (sample R s) (X row)| +
      ent (sample R s) (fun w => P.res (X row w)) ≤ 320 * K row s :=
  canonical_spec (ent (sample R s) (X row))
    (fun P => ent (sample R s) (fun w => P.res (X row w)))
    (K row s) (exists_parts row hs)

theorem chooseParts_double_eq (s : Finset Ω) :
    chooseParts (sample R s) (X row) = chooseParts (single R s) (mask row) :=
  chooseParts_congr (ent_X_single row s id) (fun P => ent_X_single row s P.res)

end
end UniformCount.LocalPFR
