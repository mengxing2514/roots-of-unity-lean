module

public import UnityRelations.MomentInductionDefs

@[expose] public section

/-! Reordering, deletion and ordered prefixes in the moment induction. -/

namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.MergedAxes

variable {a A : ℝ} {B C P T : List ℕ} {p q r d : ℕ}

theorem allowed_step (h : Allowed a B) (step : Move a B C) : Allowed a C := by
  obtain ⟨X,hd,hx,path⟩ := h
  exact ⟨X,hd,hx,path.tail step⟩

theorem allowed_perm (h : Allowed a B) (e : B.Perm C) : Allowed a C :=
  allowed_step h (.reorder e)

theorem allowed_tail (h : Allowed a (d :: B)) : Allowed a B :=
  allowed_step h (.delete d B)

theorem allowed_prefix (h : Allowed a (B ++ T)) : Allowed a B := by
  have ha : Allowed a (T ++ B) := allowed_perm h List.perm_append_comm
  clear h
  induction T with
  | nil => exact ha
  | cons t T ih => exact ih (allowed_tail ha)

/-- A maximum is moved to the front, retaining all other occurrences. -/
theorem peak_split (h : 1 < peak B) :
    ∃ C, B.Perm (peak B :: C) ∧ peak C ≤ peak B := by
  induction B with
  | nil => exact False.elim ((lt_irrefl 1) h)
  | cons p B ih =>
    change 1 < max p (peak B) at h
    change ∃ C, (p :: B).Perm (max p (peak B) :: C) ∧ peak C ≤ max p (peak B)
    rcases le_total (peak B) p with hp | hp
    · rw [max_eq_left hp]
      exact ⟨B,.refl _,hp⟩
    · rw [max_eq_right hp] at h ⊢
      obtain ⟨C,hC,hC'⟩ := ih h
      exact ⟨p :: C,(hC.cons p).trans (.swap ..),max_le hp hC'⟩

theorem peak_le_of_forall (hp : 1 ≤ p) (h : ∀ d ∈ B, d ≤ p) : peak B ≤ p := by
  induction B with
  | nil => exact hp
  | cons d B ih =>
    exact max_le (h d (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem d hx))

/-- A prefix with its next entry is allowed and is no longer than the
merged list. The next entry is maximal in this shorter list. -/
theorem ordered_prefix (ha : 1/2 < a) (h : Allowed a (r :: B))
    (e : P ++ d :: T = (B ++ [r]).insertionSort (· ≤ ·)) :
    Allowed a (d :: P) ∧ peak P ≤ d ∧ P.length ≤ B.length := by
  have perm : (P ++ d :: T).Perm (r :: B) := by
    rw [e]
    exact (List.perm_insertionSort _ _).trans
      (List.perm_append_comm (l₁ := B) (l₂ := [r]))
  have hallowed : Allowed a ((P ++ [d]) ++ T) := by
    simpa only [List.append_assoc,List.singleton_append] using allowed_perm h perm.symm
  have had : Allowed a (d :: P) :=
    allowed_perm (allowed_prefix hallowed) (List.perm_append_comm (l₁ := P) (l₂ := [d]))
  have hd := had.axes ha d (List.mem_cons_self ..)
  have hpw : (P ++ d :: T).Pairwise (· ≤ ·) := by
    rw [e]
    exact List.pairwise_insertionSort _ _
  refine ⟨had,peak_le_of_forall (by omega) ?_,?_⟩
  · exact fun i hi => (List.pairwise_append.mp hpw).2.2 i hi d (List.mem_cons_self ..)
  · have hl := perm.length_eq
    simp only [List.length_append,List.length_cons] at hl
    omega

theorem moment_perm (M : Moments) (e : B.Perm C) (p : ℕ) : M.E B p = M.E C p := by
  have h := M.reorder (e.append_right [p])
  rw [M.append,M.append,M.reorder e] at h
  exact add_left_cancel (mul_left_cancel₀ (pow_pos (M.positive C) p).ne' h)

theorem target_perm (e : B.Perm C) (A : ℝ) (p : ℕ) : target A B p = target A C p := by
  unfold target budget eta
  rw [e.prod_eq,(e.map (fun b : ℕ => Real.exp (-A*b/20))).sum_eq]

end Unity.MomentInduction
