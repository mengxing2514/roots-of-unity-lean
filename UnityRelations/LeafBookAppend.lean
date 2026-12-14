module

public import UnityRelations.LeafBookBatch
public import UnityRelations.LeafBookForm
public import UnityRelations.LeafPotential

/-!
# Adjoining a row and one constraint

The old part of the constraint is known before the new roots have been
specified. Once their positions are fixed, introduce one variable per
occurrence. A constraint with zero new part can also fix the value of
the old part alone.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafBook
open Finset Real Unity.LeafPotential Unity.LeafShift Unity.Correlation
open scoped Classical

variable {α J : Type} [Fintype J] {H r : ℕ} {A : ℝ}

namespace Book

abbrev append (U : Book α) (b : U.I → ℂ) (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ) :
    Book α where
  I := U.I ⊕ J
  G := U.G × ℂ
  a := col U.a b Q
  x := (U.x, y)
  c w := Sum.elim (U.c w) (c w)

theorem append_size (U : Book α) (b : U.I → ℂ) (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ) :
    (U.append b Q y c).size = U.size + Fintype.card J := Fintype.card_sum

theorem append_extends (U : Book α) (b : U.I → ℂ) (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ)
    (s : Finset α) : Extends s U (U.append b Q y c) := by
  rintro z _ f ⟨v, hv⟩
  refine ⟨Sum.elim v (fun _ => 0), fun w hw => ?_⟩
  change (∑ i : U.I ⊕ J, ((Sum.elim (U.c w) (c w) i : ℤ) : ℂ) * Sum.elim v (fun _ => 0) i) = f w
  rw [Fintype.sum_sum_type]
  simp [hv w hw]

theorem append_known (U : Book α) (b : U.I → ℂ) (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ)
    (s : Finset α) (j : J) : Known s (U.append b Q y c) (fun w => (c w j : ℂ)) := by
  refine ⟨fun i => if i = Sum.inr j then 1 else 0, fun w _ => ?_⟩
  rw [sum_eq_single (Sum.inr j)]
  · simp [append]
  · exact fun i _ hi => by simp [hi]
  · simp

theorem append_valid {s : Finset α} {U : Book α} (h : Valid H s U)
    (b : U.I → ℂ) (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ)
    (hc : ∀ w ∈ s, ∀ j, (c w j).natAbs ≤ H)
    (he : ∀ w ∈ s, form U b w + (∑ j, (c w j : ℂ) * Q j) = y) :
    Valid H s (U.append b Q y c) := by
  intro w hw
  constructor
  · change (∑ i, Sum.elim (U.c w) (c w) i • col U.a b Q i) = (U.x, y)
    apply Prod.ext
    · simp [Fintype.sum_sum_type, col, joint, Prod.fst_sum, (h w hw).1]
    · simp only [Fintype.sum_sum_type, col, joint, Prod.snd_add, Prod.snd_sum, Sum.elim_inl,
        Sum.elim_inr, Prod.smul_snd, zsmul_eq_mul]
      exact he w hw
  · rintro (i|j)
    · exact (h w hw).2 i
    · exact hc w hw j

end Book

namespace Batch

variable (U : Batch α H) (b : U.book.I → ℂ) (Q : J → ℂ) (y : ℂ) (c : α → J → ℤ)

def append (hc : ∀ w ∈ U.s, ∀ j, (c w j).natAbs ≤ H)
    (he : ∀ w ∈ U.s, form U.book b w + (∑ j, (c w j : ℂ) * Q j) = y) : Batch α H :=
  ⟨U.s, U.book.append b Q y c, U.ne, Book.append_valid U.valid b Q y c hc he⟩

theorem log_cutoff (r : ℕ) : log ((2^r : ℕ) : ℝ) ≤ (r:ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

theorem charge (hA : 0 ≤ A) (hr : 1 ≤ r)
    (hc : ∀ w ∈ U.s, ∀ j, (c w j).natAbs ≤ H)
    (he : ∀ w ∈ U.s, form U.book b w + (∑ j, (c w j : ℂ) * Q j) = y)
    (e : ℝ)
    (hE : e ≤ E (col U.book.a b Q) (2^r) (U.book.x,y) - E U.book.a (2^r) U.book.x) :
    U.score A r + A * (delta U.book.a b (2^r) / r + (2:ℝ)^r * r * e) ≤
      (U.append b Q y c hc he).score A r + 12*A*(Fintype.card J : ℝ) := by
  let P := (2:ℕ)^r
  have hP : 2 ≤ P := power_ge hr
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have h₁ := log_F_col_le U.book.a b Q hP
  have h₂ := mul_le_mul_of_nonneg_left (log_cutoff r)
    (by positivity : (0:ℝ) ≤ 12 * (Fintype.card J:ℝ))
  have hh : -log (F U.book.a (t P) 0) / r + delta U.book.a b P / r ≤
      -log (F (col U.book.a b Q) (t P) 0) / r + 12 * Fintype.card J := by
    rw [← add_div, div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
    unfold P at *
    linarith only [h₁, h₂]
  have h₃ := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 2^r * r)
  change log U.s.card + A * (-log (F U.book.a (t P) 0) / r +
    (2:ℝ)^r * r * E U.book.a P U.book.x) + _ ≤
    log U.s.card + A * (-log (F (col U.book.a b Q) (t P) 0) / r +
    (2:ℝ)^r * r * E (col U.book.a b Q) P (U.book.x,y)) + _
  unfold P at *
  linarith only [mul_le_mul_of_nonneg_left hh hA, mul_le_mul_of_nonneg_left h₃ hA]

end Batch
end Unity.LeafBook
