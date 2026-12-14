import UniformCount.TrialSwap

/-! Independence across tag classes and invariance of a single node's
posterior marginal under arbitrary changes outside that node. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C B : Type}
  [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C] [Fintype B] [Mul G]

private theorem prior_data (a : K) (z : S → K → G) (w u : World R K S G C)
    (h : u ∈ prior a z w) :
    u.2 = w.2 ∧ shuffled a z u = shuffled a z w ∧ tags a u = tags a w := by
  have he : obs a z u = obs a z w := (mem_cell.mp h).2
  exact ⟨prefix_eq_of_obs_eq a z he, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem mean_next_independent (a : K) (z : S → K → G) (w : World R K S G C)
    (D : C → Prop) (F H : (R × K → Bit) → ℝ)
    (hF : ∀ x y : R × K → Bit, (∀ i, D (tags a w i) → x i = y i) → F x = F y)
    (hH : ∀ x y : R × K → Bit, (∀ i, ¬D (tags a w i) → x i = y i) → H x = H y) :
    mean (posterior a z w) (fun p => F (next a p) * H (next a p)) =
      mean (posterior a z w) (fun p => F (next a p)) *
        mean (posterior a z w) (fun p => H (next a p)) := by
  apply mean_next_cross (dR := fun r => D (w.2 r)) (dU := fun i => D (tags a w i))
    _ F H hF hH
  intro u hu v hv
  obtain ⟨hpu, hsu, htu⟩ := prior_data a z w u hu
  obtain ⟨hpv, hsv, htv⟩ := prior_data a z w v hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← hpu, ← htu]
    rfl
  · intro i
    rw [← hpv, ← htv]
    rfl
  · intro i _
    rw [hsu, hsv]
  · intro i _
    rw [hpu, ← hpv, htu, ← htv]
    rfl
  · intro i _
    rw [hpv, ← hpu, htv, ← htu]
    rfl

/-- The tag values can be renamed between the two worlds. Matching the
selected row and slot sets and their root observations suffices. -/
theorem mean_next_eq (a : K) (z : S → K → G)
    (w : World R K S G C) (w' : World R K S G B) (c : C) (b : B)
    (hr : ∀ r, w.2 r = c ↔ w'.2 r = b)
    (hu : ∀ i, tags a w i = c ↔ tags a w' i = b)
    (he : ∀ i, tags a w i = c → shuffled a z w i = shuffled a z w' i)
    (F : (R × K → Bit) → ℝ)
    (hF : ∀ x y : R × K → Bit, (∀ i, tags a w i = c → x i = y i) → F x = F y) :
    mean (posterior a z w) (fun p => F (next a p)) =
      mean (posterior a z w') (fun p => F (next a p)) := by
  have hfit : ∀ u ∈ prior a z w, ∀ v ∈ prior a z w',
      CutFits a z (fun r => w.2 r = c) (fun i => tags a w i = c) u v := by
    intro u hwu v hwv
    obtain ⟨hpu, hsu, htu⟩ := prior_data a z w u hwu
    obtain ⟨hpv, hsv, htv⟩ := prior_data a z w' v hwv
    have hl : Aligned a (fun r => w.2 r = c) (fun i => tags a w i = c) u := by
      intro i
      rw [← hpu, ← htu]
      rfl
    have hright : Aligned a (fun r => w.2 r = c) (fun i => tags a w i = c) v := by
      intro i
      change w.2 (src a v i) = c ↔ tags a w i = c
      rw [hr, hu, ← hpv, ← htv]
      rfl
    refine ⟨hl, hright, ?_, ?_, ?_⟩
    · intro i hi
      rw [hsu, hsv]
      exact he i hi
    · intro i hi
      rw [hpu, htu]
      exact ((hright i).mpr hi).trans hi.symm
    · intro i hi
      rw [hpv, htv]
      exact ((hr _).mp ((hl i).mpr hi)).trans ((hu i).mp hi).symm
  have h := mean_next_cross hfit F (fun _ => 1) hF (fun _ _ _ => rfl)
  simpa only [mul_one, mean_const (posterior_nonempty a z w)] using h

end UniformCount.Trial
