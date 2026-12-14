module

public import UnityRelations.RoughRowsDefs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

/-! Partition the actual occurrences by their first projection, and
recover the full roots from the rows and the specified exceptions. -/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Finset
open scoped Classical

variable {n d : ℕ} {B : Finset ℂ} {M N : Multiset ℂ}

private theorem sum_indicator (B : Finset ℂ) (z x : ℂ) :
    (∑ b : B, if x = b.val then ({z} : Multiset ℂ) else 0) =
      if x ∈ B then {z} else 0 := by
  by_cases hx : x ∈ B
  · rw [ite_eq_left hx,sum_eq_single (⟨x,hx⟩ : B)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right (fun he => hb (Subtype.ext he.symm))
    · simp
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun b _ => ite_eq_right (fun he : x = b.val => hx (he.symm ▸ b.property))

theorem partition (n d : ℕ) (B : Finset ℂ) (M : Multiset ℂ) :
    outside n d B M + (∑ b : B, M.filter (fun z => proj n d z = b.val)) = M := by
  unfold outside
  induction M using Multiset.induction_on with
  | empty => simp
  | cons z M ih =>
    simp only [Multiset.filter_cons,sum_add_distrib,sum_indicator]
    rw [add_add_add_comm,ih]
    by_cases hz : proj n d z ∈ B <;> simp [hz]

theorem length_eq (n d : ℕ) (B : Finset ℂ) (M : Multiset ℂ) :
    (outside n d B M).card + (∑ b : B, multiplicity n d B M b) = M.card := by
  have he := congrArg Multiset.card (partition n d B M)
  rw [Multiset.card_add,Multiset.card_sum] at he
  exact he

theorem rows_card (n d : ℕ) (B : Finset ℂ) (M : Multiset ℂ) (b : B) :
    (rows n d B M b).card = multiplicity n d B M b := Multiset.card_map ..

theorem Valid.recover (h : Valid n d M) (hc : n.Coprime d) (B : Finset ℂ) :
    outside n d B M + (∑ b : B, (rows n d B M b).map (fun z => b.val*z)) = M := by
  refine Eq.trans (congrArg (outside n d B M + ·) (sum_congr rfl ?_)) (partition n d B M)
  intro b _
  rw [rows,Multiset.map_map]
  refine Eq.trans (Multiset.map_congr rfl ?_) (Multiset.map_id' _)
  intro z hz
  obtain ⟨hM,he⟩ := Multiset.mem_filter.mp hz
  change b.val * proj d n z = z
  rw [← he,proj_mul_proj hc (h.1 z hM)]

theorem Valid.eq_of_rows (h : Valid n d M) (h' : Valid n d N) (hc : n.Coprime d)
    (ho : outside n d B M = outside n d B N) (hr : rows n d B M = rows n d B N) :
    M = N := by
  calc
    M = _ := (h.recover hc B).symm
    _ = _ := by rw [ho,hr]
    _ = N := h'.recover hc B

end Unity.RoughRows
end
