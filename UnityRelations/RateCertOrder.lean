module

public import UnityRelations.RateCertJet
public import UnityRelations.SmallRows

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

namespace Certificate

/-! Positivity of polynomials and of the mixed differences used at 7. -/

def Pos (P : ℚ[X]) : Prop := ∀ n, 0 ≤ P.coeff n

namespace Pos

variable {P Q : ℚ[X]}

theorem zero : Pos 0 := by simp [Pos]

theorem const {q : ℚ} (hq : 0 ≤ q) : Pos (C q) := by
  intro n
  rw [coeff_C]
  split <;> simp [hq]

theorem one : Pos 1 := by simpa using const (by norm_num : (0 : ℚ) ≤ 1)

theorem indet : Pos X := by
  intro n
  rw [coeff_X]
  split <;> simp

theorem add (hp : Pos P) (hq : Pos Q) : Pos (P + Q) := by
  intro n
  rw [coeff_add]
  exact add_nonneg (hp n) (hq n)

theorem mul (hp : Pos P) (hq : Pos Q) : Pos (P * Q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun ij _ => mul_nonneg (hp ij.1) (hq ij.2))

theorem pow (hp : Pos P) (m : ℕ) : Pos (P ^ m) := by
  induction m with
  | zero => simpa using one
  | succ m ih => rw [pow_succ]; exact ih.mul hp

theorem diff (hp : Pos P) : Pos (derivative P) := by
  intro n
  rw [coeff_derivative]
  exact mul_nonneg (hp _) (by positivity)

theorem gap (hp : Pos P) (hq : Pos Q) (k : ℕ) : Pos ((Q + P) ^ k - Q ^ k) := by
  induction k with
  | zero => simpa using zero
  | succ k ih =>
    rw [show (Q + P) ^ (k + 1) - Q ^ (k + 1) =
      ((Q + P) ^ k - Q ^ k) * (Q + P) + Q ^ k * P by ring]
    exact (ih.mul (hq.add hp)).add ((hq.pow _).mul hp)

/-- Increasing the background term Q by R increases the whole power increment. -/
theorem mixed {R : ℚ[X]} (hp : Pos P) (hq : Pos Q) (hr : Pos R) (k : ℕ) :
    Pos (((Q + R + P) ^ k - (Q + R) ^ k) - ((Q + P) ^ k - Q ^ k)) := by
  induction k with
  | zero => simpa using zero
  | succ k ih =>
    rw [show ((Q + R + P) ^ (k + 1) - (Q + R) ^ (k + 1)) -
        ((Q + P) ^ (k + 1) - Q ^ (k + 1)) =
        (((Q + R + P) ^ k - (Q + R) ^ k) - ((Q + P) ^ k - Q ^ k)) * (Q + R + P) +
        ((Q + P) ^ k - Q ^ k) * R + ((Q + R) ^ k - Q ^ k) * P by ring]
    exact ((ih.mul ((hq.add hr).add hp)).add ((hp.gap hq _).mul hr)).add ((hr.gap hq _).mul hp)

theorem at_least_constant (hp : Pos P) {x : ℚ} (hx : 0 ≤ x) : P.coeff 0 ≤ P.eval x := by
  rw [eval_eq_sum_range]
  simpa only [pow_zero, mul_one] using Finset.single_le_sum
    (f := fun i => P.coeff i * x ^ i)
    (fun i _ => mul_nonneg (hp i) (pow_nonneg hx i))
    (Finset.mem_range.mpr (Nat.succ_pos P.natDegree))

end Pos

abbrev Triple := ℚ × ℚ × ℚ

def top (P : ℚ[X]) : Triple := (P.coeff 0, P.coeff 1, P.coeff 2)

def mult (j k : Triple) : Triple :=
  (j.1 * k.1, j.2.1 * k.1 + j.1 * k.2.1,
    j.2.2 * k.1 + j.2.1 * k.2.1 + j.1 * k.2.2)

theorem decode_mult (j k : Jet) : decode (mulJet j k) = mult (decode j) (decode k) :=
  decode_mul _ _

theorem top_zero : top 0 = 0 := by simp [top]

theorem top_one : top 1 = (1, 0, 0) := by norm_num [top, coeff_one]

theorem top_add (P Q : ℚ[X]) : top (P + Q) = top P + top Q := by
  simp only [top, coeff_add, Prod.mk_add_mk]

theorem top_sub (P Q : ℚ[X]) : top (P - Q) = top P - top Q := by
  simp only [top, coeff_sub, Prod.mk_sub_mk]

theorem top_scale (c : ℚ) (P : ℚ[X]) : top (C c * P) = c • top P := by
  simp only [top, coeff_C_mul, Prod.smul_mk, smul_eq_mul]

theorem top_mul (P Q : ℚ[X]) : top (P * Q) = mult (top P) (top Q) := by
  simp only [top, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mult, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num
  exact ⟨by ring, by ring⟩

theorem top_pos {P : ℚ[X]} (hp : Pos P) : 0 ≤ top P :=
  ⟨hp 0, hp 1, hp 2⟩

theorem mult_nonneg {u v : Triple} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ mult u v :=
  ⟨mul_nonneg hu.1 hv.1,
   add_nonneg (mul_nonneg hu.2.1 hv.1) (mul_nonneg hu.1 hv.2.1),
   add_nonneg (add_nonneg (mul_nonneg hu.2.2 hv.1)
     (mul_nonneg hu.2.1 hv.2.1)) (mul_nonneg hu.1 hv.2.2)⟩

theorem mult_le {u v a b : Triple} (hu : u ≤ a) (hv : v ≤ b)
    (hv0 : 0 ≤ v) (ha0 : 0 ≤ a) : mult u v ≤ mult a b :=
  ⟨mul_le_mul hu.1 hv.1 hv0.1 ha0.1,
   add_le_add (mul_le_mul hu.2.1 hv.1 hv0.1 ha0.2.1) (mul_le_mul hu.1 hv.2.1 hv0.2.1 ha0.1),
   add_le_add (add_le_add (mul_le_mul hu.2.2 hv.1 hv0.1 ha0.2.2)
     (mul_le_mul hu.2.1 hv.2.1 hv0.2.1 ha0.2.1)) (mul_le_mul hu.1 hv.2.2 hv0.2.2 ha0.1)⟩

theorem mult_diff (u v j x : Triple) :
    mult u j - mult v (j - x) = mult (u - v) j + mult v x := by
  simp only [mult, Prod.fst_sub, Prod.snd_sub, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- A lower approximation and its three nonnegative Taylor coefficients. -/
structure Lower (u : Triple) (P : ℚ[X]) : Prop where
  pos : Pos P
  nn : 0 ≤ u
  le : u ≤ top P

namespace Lower

variable {u v : Triple} {P Q : ℚ[X]}

theorem of_exact (hp : Pos P) (he : u = top P) : Lower u P :=
  ⟨hp, he.symm ▸ top_pos hp, he.le⟩

theorem zero : Lower 0 0 := of_exact Pos.zero top_zero.symm

theorem add (hu : Lower u P) (hv : Lower v Q) : Lower (u + v) (P + Q) :=
  ⟨hu.pos.add hv.pos,
    ⟨add_nonneg hu.nn.1 hv.nn.1, add_nonneg hu.nn.2.1 hv.nn.2.1,
     add_nonneg hu.nn.2.2 hv.nn.2.2⟩, by
    rw [top_add]
    exact ⟨add_le_add hu.le.1 hv.le.1, add_le_add hu.le.2.1 hv.le.2.1,
      add_le_add hu.le.2.2 hv.le.2.2⟩⟩

theorem mul (hu : Lower u P) (hv : Lower v Q) : Lower (mult u v) (P * Q) :=
  ⟨hu.pos.mul hv.pos, mult_nonneg hu.nn hv.nn, by
    rw [top_mul]
    exact mult_le hu.le hv.le hv.nn (top_pos hu.pos)⟩

theorem scale_by {c : ℚ} (hc : 0 ≤ c) (hu : Lower u P) : Lower (c • u) (C c * P) := by
  refine ⟨(Pos.const hc).mul hu.pos, ?_, ?_⟩
  · exact ⟨mul_nonneg hc hu.nn.1, mul_nonneg hc hu.nn.2.1, mul_nonneg hc hu.nn.2.2⟩
  · rw [top_scale]
    exact ⟨mul_le_mul_of_nonneg_left hu.le.1 hc, mul_le_mul_of_nonneg_left hu.le.2.1 hc,
      mul_le_mul_of_nonneg_left hu.le.2.2 hc⟩

theorem diff {j : Jet} (hu : Lower (decode j) P) :
    Lower (decode (deriv j)) (derivative P) := by
  rw [decode_deriv]
  have h : (derivative P).coeff 1 = 2 * P.coeff 2 := by
    rw [coeff_derivative]
    norm_num
    ring
  have h' : (derivative P).coeff 0 = P.coeff 1 := by simp [coeff_derivative]
  refine ⟨hu.pos.diff, ⟨hu.nn.2.1, mul_nonneg (by norm_num) hu.nn.2.2, le_rfl⟩, ?_⟩
  unfold top
  rw [h, h']
  exact ⟨hu.le.2.1, mul_le_mul_of_nonneg_left hu.le.2.2 (by norm_num), hu.pos.diff 2⟩

theorem pow {j : Jet} (hu : Lower (decode j) P) (d : ℕ) :
    Lower (decode (powJet j d)) (P ^ d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact of_exact Pos.one (by simp [decode, powJet, top_one])
  | succ d ih =>
    rw [powJet, decode_mult, pow_succ]
    exact ih.mul hu

/-- The update is monotone in the excess of F over the translated variable X. -/
theorem gap {x j : Jet} (hx : Lower (decode x) Q) (hj : Lower (decode j) P)
    (he : Lower (decode j - decode x) (P - Q)) (d : ℕ) :
    Lower (decode (powJet j d) - decode (powJet (subJet j x) d))
      (P ^ d - (P - Q) ^ d) := by
  have ht : Lower (decode (subJet j x)) (P - Q) := by rw [decode_sub]; exact he
  induction d with
  | zero => simp only [powJet, pow_zero, sub_self]; exact zero
  | succ d ih =>
    rw [powJet, powJet, decode_mult, decode_mult, decode_sub, mult_diff,
      show P ^ (d + 1) - (P - Q) ^ (d + 1) =
        (P ^ d - (P - Q) ^ d) * P + (P - Q) ^ d * Q by ring]
    exact (ih.mul hj).add ((ht.pow d).mul hx)

end Lower

end Certificate

end Unity.Marked.Small
end
