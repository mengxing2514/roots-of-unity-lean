module

public import UnityRelations.LeafBookAppend
public import UnityRelations.LeafRegister
public import UnityRelations.MiddleGoal

/-!
# Updating the registered coefficient variables

In an ordinary step retain the joint constraint. If the old contribution
has already been determined, impose the old equation alone. In either
case the new occurrences retain individual labels.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafBook
open Finset Real Unity.LeafPotential Unity.LeafShift Unity.Correlation
open scoped Classical

variable {α J : Type} [Fintype J] {H r : ℕ} {A : ℝ}

namespace Batch
variable (U : Batch α H) (b : U.book.I → ℂ)

theorem old_pos {P : ℕ} (hP : 2 ≤ P) {w : α} (hw : w ∈ U.s) :
    0 < F (joint U.book.a b) (t P) (U.book.x, form U.book b w) := by
  refine F_pos _ hP (U.book.c w) ?_
  apply Prod.ext
  · simp [Prod.fst_sum, joint, (U.valid w hw).1]
  · simp [Prod.snd_sum, joint, zsmul_eq_mul, form]

theorem ordinary (hA : 0 ≤ A) (hr : 1 ≤ r)
    (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ)
    (hc : ∀ w ∈ U.s, ∀ j, (c w j).natAbs ≤ H)
    (he : ∀ w ∈ U.s, form U.book b w + (∑ j, (c w j : ℂ) * Q j) = y) :
    ∃ V : Batch α H, U.Next V ∧ V.s = U.s ∧ V.book.size = U.book.size + Fintype.card J ∧
      (∀ j, Known V.s V.book (fun w => (c w j : ℂ))) ∧
      U.score A r + A * (delta U.book.a b (2^r) / r) ≤
        V.score A r + 12*A*(Fintype.card J : ℝ) := by
  let V := U.append b Q y c hc he
  have hP := power_ge hr
  have hE := E_col_ge U.book.a b Q hP (U.prob_pos hP) (y := y) (V.prob_pos hP)
  refine ⟨V, ⟨Subset.refl _, Book.append_extends _ _ _ _ _ _⟩, rfl,
    Book.append_size .., Book.append_known _ _ _ _ _ _, ?_⟩
  simpa only [mul_zero, add_zero] using U.charge b Q y c hA hr hc he 0 (sub_nonneg.mpr hE)

theorem measured (hA : 0 ≤ A) (hr : 1 ≤ r)
    (y : ℂ) (c : α → J → ℤ) (hc : ∀ w ∈ U.s, ∀ j, (c w j).natAbs ≤ H)
    (he : ∀ w ∈ U.s, form U.book b w = y) (e : ℝ)
    (hE : e ≤ E (joint U.book.a b) (2^r) (U.book.x,y) - E U.book.a (2^r) U.book.x) :
    ∃ V : Batch α H, U.Next V ∧ V.s = U.s ∧ V.book.size = U.book.size + Fintype.card J ∧
      (∀ j, Known V.s V.book (fun w => (c w j : ℂ))) ∧
      U.score A r + A * (delta U.book.a b (2^r) / r + (2:ℝ)^r * r * e) ≤
        V.score A r + 12*A*(Fintype.card J : ℝ) := by
  let Q : J → ℂ := fun _ => 0
  have he' (w) (hw : w ∈ U.s) : form U.book b w + (∑ j, (c w j : ℂ) * Q j) = y := by
    simp [Q, he w hw]
  let V := U.append b Q y c hc he'
  have hP := power_ge hr
  obtain ⟨w, hw⟩ := U.ne
  have hx := U.old_pos b hP hw
  rw [he w hw] at hx
  have hfree : col U.book.a b Q = free (joint U.book.a b) J := by
    funext i
    cases i <;> rfl
  refine ⟨V, ⟨Subset.refl _, Book.append_extends _ _ _ _ _ _⟩, rfl,
    Book.append_size .., Book.append_known _ _ _ _ _ _, U.charge b Q y c hA hr hc he' e ?_⟩
  rwa [hfree, E_free _ _ hP hx]

theorem register_only {τ : Type} [Fintype τ] (hA : 0 ≤ A) (hr : 1 ≤ r)
    (L : α → τ → MiddleScan.Row) (M : τ → Multiset ℂ)
    (hm : ∀ w ∈ U.s, ∀ i, (L w i).map Prod.fst = M i)
    (hb : ∀ w ∈ U.s, ∀ i, ∀ z ∈ L w i, z.2.natAbs ≤ H) :
    ∃ V : Batch α H, U.Next V ∧ V.s = U.s ∧
      (∀ i, KnownRow V.s V.book (fun w => L w i)) ∧
      ∀ w ∈ V.s, V.book.size = U.book.size + MiddleGoal.width (L w) ∧
        U.score A r ≤ V.score A r + 12*A*MiddleGoal.width (L w) := by
  obtain ⟨J, fi, Q, c, hJ, hc, _, hk⟩ := LeafRegister.register L M (fun _ => 0) hm hb
  obtain ⟨V, hv, hs, hn, hknown, hscore⟩ := U.ordinary (fun _ => 0) hA hr (fun _ => 0) 0 c hc
    (by simp [form])
  refine ⟨V, hv, hs, hk V.s hv.1 V.book hknown, ?_⟩
  intro w hw
  have hw' : Fintype.card J = MiddleGoal.width (L w) := by
    rw [hJ, MiddleGoal.width]
    exact sum_congr rfl fun i _ => by rw [← hm w (hv.1 hw) i, Multiset.card_map]
  rw [← hw']
  have hδ := delta_nonneg U.book.a (fun _ => 0) (power_ge hr)
  exact ⟨hn, (le_add_of_nonneg_right (mul_nonneg hA (div_nonneg hδ (Nat.cast_nonneg _)))).trans
    hscore⟩

end Batch
end Unity.LeafBook
