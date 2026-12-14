import UniformCount.TrialParts

/-! Equality of means of all tests preserves entropy and the chosen partition. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {Ω Γ α : Type}

private def selfInformation (s : Finset Ω) (x : Ω → α) (a : α) : ℝ :=
  -Real.log (mean s (fun u => if x u = a then 1 else 0)) / Real.log 2

private theorem ent_as_mean_info {s : Finset Ω} (hs : s.Nonempty) (x : Ω → α) :
    ent s x = mean s (fun w => selfInformation s x (x w)) := by
  unfold ent
  rw [← mean_const hs (bitLog s.card), ← mean_sub]
  apply mean_congr
  intro w hw
  have hp : mean s (fun u => if x u = x w then 1 else 0) =
      ((cell s x w).card : ℝ) / s.card := by
    rw [mean, ← sum_filter]
    simp [cell]
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hcell : (0 : ℝ) < (cell s x w).card :=
    Nat.cast_pos.mpr (card_pos.mpr (cell_nonempty x hw))
  rw [selfInformation, hp, Real.log_div hcell.ne' hpos.ne']
  unfold bitLog
  ring

theorem ent_eq_of_all_means {s : Finset Ω} {t : Finset Γ} (hs : s.Nonempty)
    (ht : t.Nonempty) {x : Ω → α} {y : Γ → α}
    (h : ∀ F : α → ℝ, mean s (fun w => F (x w)) = mean t (fun w => F (y w))) :
    ent s x = ent t y := by
  have he : selfInformation s x = selfInformation t y := by
    funext a
    unfold selfInformation
    rw [h (fun b => if b = a then 1 else 0)]
  rw [ent_as_mean_info hs x, ent_as_mean_info ht y, h (selfInformation s x), he]

variable {R K S G C B : Type} [Fintype R] [Fintype K] [Fintype S]
  [Fintype G] [Fintype C] [Fintype B] [Mul G] (a : K) (z : S → K → G)

omit [Fintype B] in
private theorem single_prior_nonempty (w : World R K S G C) :
    (LocalPFR.single R (prior a z w)).Nonempty := by
  refine ⟨(w, fun _ => 0), ?_⟩
  rw [LocalPFR.mem_single]
  exact cell_mem _ (mem_univ w)

/-- Equality of all tests on the next mask restricted to U suffices, even
when the two worlds use different prefix alphabets. -/
theorem onNode_eq_of_all_means (w : World R K S G C) (w' : World R K S G B)
    (U : Finset (R × K))
    (h : ∀ F : (↥U → Bit) → ℝ,
      mean (LocalPFR.single R (prior a z w)) (fun p => F (fun u => next a p u.val)) =
      mean (LocalPFR.single R (prior a z w')) (fun p => F (fun u => next a p u.val))) :
    onNode a z w U = onNode a z w' U := by
  have hs := single_prior_nonempty a z w
  have ht := single_prior_nonempty a z w'
  unfold onNode
  apply LocalPFR.chooseParts_congr
  · exact ent_eq_of_all_means hs ht h
  · intro P
    exact ent_eq_of_all_means hs ht (fun F => h (fun x => F (P.res x)))

end UniformCount.Trial
