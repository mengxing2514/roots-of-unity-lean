module

public import UnityRelations.AxisModelDefs
public import UnityRelations.CorrelationMoments

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model

open Unity.HeavyRows Unity.MomentInsertion
open scoped Classical

variable (M : Model)

theorem energy_eq {B : List ℕ} {p : ℕ} (hB : 0 ∉ B) (hp : 0 < p) :
    M.energy B p = moment (M.run B).f p := by
  simp only [energy, hB, hp.ne', or_self, ite_false]

theorem zeroMass_eq {B : List ℕ} (hB : 0 ∉ B) :
    M.zeroMass B = F (M.run B).a (M.run B).t 0 := by
  simp [zeroMass, hB]

theorem normal : Normal M.f where
  nonneg := Correlation.f_nonneg M.a M.t_nonneg
  one := Correlation.f_zero M.a M.t_nonneg M.t_lt_one
  le_one := Correlation.f_le_one M.a M.t_nonneg M.t_lt_one
  summable := Correlation.summable_f M.a M.t_nonneg M.t_lt_one

theorem f_pos (hgen : AddSubgroup.closure (Set.range M.a) = ⊤) (x : M.G) : 0 < M.f x :=
  Correlation.f_pos M.a M.t_pos M.t_lt_one hgen x

theorem zeroMass_pos (B : List ℕ) : 0 < M.zeroMass B := by
  unfold zeroMass
  split
  · exact zero_lt_one
  · exact lt_of_lt_of_le zero_lt_one (one_le_F_zero _ (M.run B).t_nonneg (M.run B).t_lt_one)

theorem energy_nonneg (B : List ℕ) (p : ℕ) : 0 ≤ M.energy B p := by
  unfold energy
  split
  · exact le_rfl
  · exact tsum_nonneg (fun x => by
      split
      · exact le_rfl
      · exact pow_nonneg ((M.run B).normal.nonneg x) p)

private def line {d : ℕ} (i : Fin d) (x : M.G) (k : Fin d) : M.G :=
  if i = k then x else 0

/-- A positive row in a fixed nonzero position supplies a copy of each
original generator supported on a single coordinate. -/
theorem step_generates (hgen : AddSubgroup.closure (Set.range M.a) = ⊤) (d : ℕ) :
    AddSubgroup.closure (Set.range (M.step d).a) = ⊤ := by
  let H : AddSubgroup (Fin d → M.G) := AddSubgroup.closure (Set.range (axis M.a d))
  have hline (i : Fin d) (x : M.G) : M.line i x ∈ H := by
    have hx : x ∈ AddSubgroup.closure (Set.range M.a) := by rw [hgen]; exact AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      apply AddSubgroup.subset_closure
      refine ⟨(i.succ, j), ?_⟩
      funext k
      simp [axis, line]
    | zero =>
      rw [show M.line i 0 = 0 by funext k; simp [line]]
      exact H.zero_mem
    | add x y _ _ hx hy =>
      rw [show M.line i (x + y) = M.line i x + M.line i y by
        funext k
        by_cases h : i = k <;> simp [line, h]]
      exact H.add_mem hx hy
    | neg x _ hx =>
      rw [show M.line i (-x) = -(M.line i x) by
        funext k
        by_cases h : i = k <;> simp [line, h]]
      exact H.neg_mem hx
  apply top_unique
  intro v _
  change (v : Fin d → M.G) ∈ H
  have he : (∑ i, M.line i (v i)) = v := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [line]
    · intro j _ hj
      simp [line, hj]
    · simp
  rw [← he]
  exact H.sum_mem (fun i _ => hline i _)

theorem run_generates (hgen : AddSubgroup.closure (Set.range M.a) = ⊤) (B : List ℕ) :
    AddSubgroup.closure (Set.range (M.run B).a) = ⊤ := by
  induction B with
  | nil => exact hgen
  | cons p B ih => exact (M.run B).step_generates ih (p - 1)

theorem peakValue_le (B : List ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : (M.run B).G, x ≠ 0 → (M.run B).f x ≤ r) : M.peakValue B ≤ r := by
  refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro z (hz | ⟨x, rfl⟩)
  · exact hz.symm ▸ hr
  · exact h x.val x.property

theorem le_peakValue {B : List ℕ} {x : (M.run B).G} (hx : x ≠ 0) :
    (M.run B).f x ≤ M.peakValue B := by
  refine le_csSup ⟨1, ?_⟩ (Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩)
  rintro z (hz | ⟨w, rfl⟩)
  · exact hz.symm ▸ zero_le_one
  · exact (M.run B).normal.le_one w.val

end Unity.Correlation.Model
end
