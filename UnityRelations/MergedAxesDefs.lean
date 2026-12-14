module

public import UnityRelations.MomentInsertion

@[expose] public section

namespace Unity.MergedAxes

open Unity.MomentInsertion

/-- All histories are allowed. Each occurrence of an entry remains separate. -/
def Allowed (a : ℝ) (B : List ℕ) : Prop :=
  ∃ X : List ℕ, X.Nodup ∧ (∀ p ∈ X, p.Prime ∧ 3 ≤ p) ∧
    Relation.ReflTransGen (Move a) X B

theorem Allowed.axes {a : ℝ} {B : List ℕ} (h : Allowed a B) (ha : 1 / 2 < a) :
    ∀ d ∈ B, 2 ≤ d := by
  obtain ⟨X, _, hx, path⟩ := h
  induction path with
  | refl => exact fun p hp => le_trans (by decide : 2 ≤ 3) (hx p hp).2
  | tail _ step ih =>
    cases step with
    | reorder perm => exact fun d hd => ih d (perm.mem_iff.mpr hd)
    | delete p X => exact fun d hd => ih d (List.mem_cons_of_mem p hd)
    | merge p q r X _ _ _ hl =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · have hq : 2 ≤ q := ih q (by simp)
        have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have hr : (1 : ℝ) < d := by nlinarith
        exact_mod_cast hr
      · exact ih d (by simp [hd])

end Unity.MergedAxes
