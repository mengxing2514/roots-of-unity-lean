module

public import UnityRelations.LeafBookDefs
public import UnityRelations.LeafPotentialCost
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cost of passing to a subfamily

The same samples need not choose the same integer coefficients. Each
restriction preserves all previous linear readouts. We charge the drop
in the logarithm of the number of samples after accounting for the
information retained in the linear equations.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafBook
open Finset Real Unity.LeafPotential Unity.Correlation
open scoped Classical

variable {α : Type} {H r : ℕ} {A : ℝ}

structure Batch (α : Type) (H : ℕ) where
  s : Finset α
  book : Book α
  ne : s.Nonempty
  valid : Valid H s book

namespace Batch
variable {U V W : Batch α H}

def start (H : ℕ) (s : Finset α) (hne : s.Nonempty) : Batch α H where
  s := s
  book := { I := Fin 0, G := ℂ, a := fun _ => 0, x := 0, c := fun _ _ => 0 }
  ne := hne
  valid := by simp [Valid]

def cut (U : Batch α H) (s : Finset α) (hs : s ⊆ U.s) (hn : s.Nonempty) : Batch α H :=
  ⟨s, U.book, hn, U.valid.mono hs⟩

def cost (A : ℝ) (r : ℕ) (U : Batch α H) : ℝ :=
  A * (-log (F U.book.a (t (2^r)) 0) / r +
    (2:ℝ)^r * r * E U.book.a (2^r) U.book.x)

def score (A : ℝ) (r : ℕ) (U : Batch α H) : ℝ := log U.s.card + U.cost A r

def Next (U V : Batch α H) : Prop := V.s ⊆ U.s ∧ Extends V.s U.book V.book

theorem Next.refl (U : Batch α H) : Next U U := ⟨Subset.refl _, Extends.refl _ _⟩

theorem Next.trans (h : U.Next V) (h' : V.Next W) : U.Next W :=
  ⟨h'.1.trans h.1, (h.2.mono h'.1).trans h'.2⟩

theorem next_cut (U : Batch α H) (s : Finset α) (hs : s ⊆ U.s) (hn : s.Nonempty) :
    U.Next (U.cut s hs hn) := ⟨hs, Extends.refl _ _⟩

theorem Next.row {L : α → MiddleScan.Row} (h : U.Next V) (hl : KnownRow U.s U.book L) :
    KnownRow V.s V.book L := (hl.mono h.1).extend h.2

theorem Next.known {f : α → ℂ} (h : U.Next V) (hf : Known U.s U.book f) :
    Known V.s V.book f := h.2 _ (Subset.refl _) _ (hf.mono h.1)

theorem cut_score (U : Batch α H) (s : Finset α) (hs : s ⊆ U.s) (hn : s.Nonempty) :
    U.score A r - (U.cut s hs hn).score A r = log U.s.card - log s.card := by
  change log U.s.card + U.cost A r - (log s.card + U.cost A r) = _
  ring

theorem card_pos (U : Batch α H) : (0:ℝ) < U.s.card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr U.ne)

theorem prob_pos (U : Batch α H) {P : ℕ} (hP : 2 ≤ P) : 0 < F U.book.a (t P) U.book.x := by
  obtain ⟨w, hw⟩ := U.ne
  exact F_pos _ hP (U.book.c w) (U.valid w hw).1

theorem power_ge (hr : 1 ≤ r) : 2 ≤ (2:ℕ)^r := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr

theorem start_score (A : ℝ) (r H : ℕ) (s : Finset α) (hs : s.Nonempty) :
    (start H s hs).score A r = log s.card := by
  have h : F (start H s hs).book.a (t (2^r)) 0 = 1 := by
    let e : Config (Fin 0) := fun _ => 0
    change F (fun _ : Fin 0 => (0:ℂ)) (t (2^r)) 0 = _
    rw [F, tsum_eq_single e]
    · simp [Correlation.value, weight]
    · exact fun z hz => (hz (Subsingleton.elim z e)).elim
  change log s.card + A * (-log (F (start H s hs).book.a (t (2^r)) 0) / r +
    (2:ℝ)^r * r * E (start H s hs).book.a (2^r) 0) = _
  simp [E,h]

theorem cost_le (U : Batch α H) (hA : 0 ≤ A) (hr : 1 ≤ r) (hh : H ≤ 2^r) :
    U.cost A r ≤ A * (2 * U.book.size) := by
  let P : ℕ := 2^r
  have hp : 2 ≤ P := power_ge hr
  have hp₁ : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hp₀ := zero_lt_one.trans_le hp₁
  have hH : (H:ℝ) ≤ P := Nat.cast_le.mpr hh
  have hR : (r:ℝ) ≤ P := Nat.cast_le.mpr (Nat.lt_two_pow_self.le)
  have hc := Real.log_nonneg (one_le_F_zero U.book.a (t_nonneg hp) (t_lt_one hp))
  obtain ⟨w, hw⟩ := U.ne
  have he := E_le U.book.a hp (U.book.c w) (U.valid w hw).1 (U.valid w hw).2
  unfold cost
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [show (2:ℝ)^r = (P:ℝ) by simp [P]]
  refine (add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (Nat.cast_nonneg r))).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ P * (r:ℝ))).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < (P:ℝ)^6)]
  calc
    _ ≤ (P:ℝ) * P * (2 * P * U.book.size) := by unfold Book.size; gcongr
    _ = 2 * U.book.size * (P:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp₁ (by decide : 3 ≤ 6))
      (by positivity)

end Batch
end Unity.LeafBook
