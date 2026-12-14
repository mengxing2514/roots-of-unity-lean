module

public import UnityRelations.RateCertOrder
public import UnityRelations.SmallRows

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

namespace Certificate

/-! The extra seven row contributions are computed exactly through
degree two before taking their derivative and rounding. -/

/-- Translation to the lower argument 33898 / 100000. -/
def t : ℚ[X] := X + C (value extendedX)

theorem t_pos : Pos t := by
  exact Pos.indet.add (Pos.const (by norm_num [value, extendedX, row, scale]))

theorem t_exact : decode extendedX = top t := by
  norm_num [decode, t, top, value, extendedX, row, scale, coeff_C, coeff_X]

theorem t_derivative (p : ℚ[X]) :
    (derivative p).comp t = derivative (p.comp t) := by
  rw [derivative_comp, t, derivative_X_add_C, one_mul]

variable {j k : Jet} {p q : ℚ[X]}

theorem exact_add (hj : decode j = top p) (hk : decode k = top q) :
    decode (addJet j k) = top (p + q) := by rw [decode_add, top_add, hj, hk]

theorem exact_sub (hj : decode j = top p) (hk : decode k = top q) :
    decode (subJet j k) = top (p - q) := by rw [decode_sub, top_sub, hj, hk]

theorem exact_mul (hj : decode j = top p) (hk : decode k = top q) :
    decode (mulJet j k) = top (p * q) := by rw [decode_mult, top_mul, hj, hk]

theorem exact_scale (c : ℤ) (hj : decode j = top p) :
    decode (scaleJet c j) = top (C (c : ℚ) * p) := by rw [decode_scale, top_scale, hj]

theorem exact_pow (hj : decode j = top p) (d : ℕ) :
    decode (powJet j d) = top (p ^ d) := by
  induction d with
  | zero => simp [decode, powJet, top_one]
  | succ d ih => rw [powJet, pow_succ]; exact exact_mul ih hj

theorem exact_A : decode (seriesA extendedX) = top (A.comp t) := by
  rw [A, add_comp, pow_comp, X_comp]
  exact exact_add t_exact (exact_pow t_exact 2)

theorem exact_H₁ : decode (typeH₁ extendedX) = top (H₁.comp t) := by
  have h := exact_add (exact_add (exact_pow exact_A 2) (exact_pow exact_A 3))
    (exact_scale 2 (exact_mul (exact_sub (exact_pow exact_A 2) (exact_pow t_exact 4))
      (exact_sub (exact_pow exact_A 3) (exact_pow t_exact 6))))
  simpa only [typeH₁, H₁, add_comp, mul_comp, pow_comp, sub_comp, X_comp, ofNat_comp,
    Nat.cast_ofNat, Int.cast_ofNat, map_ofNat, mul_assoc] using h

theorem exact_B₁ : decode (typeB₁ extendedX) = top (B₁.comp t) := by
  have h := exact_add (exact_pow exact_A 2)
    (exact_scale 4 (exact_mul (exact_pow t_exact 3)
      (exact_sub (exact_pow exact_A 3) (exact_pow t_exact 6))))
  simpa only [typeB₁, B₁, add_comp, mul_comp, pow_comp, sub_comp, X_comp, ofNat_comp,
    Nat.cast_ofNat, Int.cast_ofNat, map_ofNat, mul_assoc] using h

theorem exact_H₂ : decode (typeH₂ extendedX) = top (H₂.comp t) := by
  have h := exact_add (exact_pow exact_A 2) (exact_scale 2 (exact_pow exact_A 4))
  simpa only [typeH₂, H₂, add_comp, mul_comp, pow_comp, ofNat_comp, Nat.cast_ofNat, Int.cast_ofNat,
    map_ofNat] using h

theorem exact_B₂ : decode (typeB₂ extendedX) = top (B₂.comp t) := by
  have h := exact_add (exact_pow exact_A 2)
    (exact_scale 2 (exact_mul (exact_pow t_exact 2) (exact_pow exact_A 3)))
  simpa only [typeB₂, B₂, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, Nat.cast_ofNat,
    Int.cast_ofNat, map_ofNat, mul_assoc] using h

def goodSeven (H B : ℚ[X]) :=
  (H ^ 7 - (H - t ^ 2) ^ 7) - (B ^ 7 - (B - t ^ 2) ^ 7)

theorem exact_seven (hh : decode j = top p) (hb : decode k = top q) :
    decode (sevenRows extendedX j k) = top (goodSeven p q) :=
  exact_sub (exact_sub (exact_pow hh 7) (exact_pow (exact_sub hh (exact_pow t_exact 2)) 7))
    (exact_sub (exact_pow hb 7) (exact_pow (exact_sub hb (exact_pow t_exact 2)) 7))

theorem pos_seven (hb : Pos (q - t ^ 2)) (hh : Pos (p - q)) : Pos (goodSeven p q) := by
  have h := (t_pos.pow 2).mixed hb hh 7
  rw [show q - t ^ 2 + (p - q) = p - t ^ 2 by ring, sub_add_cancel, sub_add_cancel] at h
  exact h

private theorem pos2 : Pos 2 := by simpa only [map_ofNat] using Pos.const (by norm_num : (0 : ℚ) ≤ 2)

private theorem pos4 : Pos 4 := by simpa only [map_ofNat] using Pos.const (by norm_num : (0 : ℚ) ≤ 4)

private theorem posA : Pos (A.comp t) := by
  rw [A, add_comp, pow_comp, X_comp]
  exact t_pos.add (t_pos.pow 2)

private theorem posA2 : Pos ((A.comp t) ^ 2 - t ^ 2) := by
  rw [A, add_comp, pow_comp, X_comp]
  exact (t_pos.pow 2).gap t_pos 2

private theorem posA3 : Pos ((A.comp t) ^ 3 - t ^ 6) := by
  rw [A, add_comp, pow_comp, X_comp, add_comm t, show t ^ 6 = (t ^ 2) ^ 3 by ring]
  exact t_pos.gap (t_pos.pow 2) 3

theorem first_pos : Pos (goodSeven (H₁.comp t) (B₁.comp t)) := by
  apply pos_seven
  · have h : B₁.comp t - t ^ 2 =
        ((A.comp t) ^ 2 - t ^ 2) + 4 * t ^ 3 * ((A.comp t) ^ 3 - t ^ 6) := by
      simp only [B₁, add_comp, mul_comp, pow_comp, sub_comp, X_comp, ofNat_comp,
        Nat.cast_ofNat]
      ring
    rw [h]
    exact posA2.add ((pos4.mul (t_pos.pow _)).mul posA3)
  · have h : H₁.comp t - B₁.comp t =
        (A.comp t) ^ 3 + 2 * t ^ 2 * ((A.comp t) ^ 3 - t ^ 6) := by
      simp only [H₁, B₁, A, add_comp, mul_comp, pow_comp, sub_comp, X_comp, ofNat_comp,
        Nat.cast_ofNat]
      ring
    rw [h]
    exact (posA.pow _).add ((pos2.mul (t_pos.pow _)).mul posA3)

theorem second_pos : Pos (goodSeven (H₂.comp t) (B₂.comp t)) := by
  apply pos_seven
  · have h : B₂.comp t - t ^ 2 =
        ((A.comp t) ^ 2 - t ^ 2) + 2 * t ^ 2 * (A.comp t) ^ 3 := by
      simp only [B₂, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, Nat.cast_ofNat]
      ring
    rw [h]
    exact posA2.add ((pos2.mul (t_pos.pow _)).mul (posA.pow _))
  · have h : H₂.comp t - B₂.comp t = 2 * t * (A.comp t) ^ 3 := by
      simp only [H₂, B₂, A, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, Nat.cast_ofNat]
      ring
    rw [h]
    exact (pos2.mul t_pos).mul (posA.pow _)

theorem bonus_comp (p q : ℚ[X]) :
    (bonus p q).comp t = C ((7 : ℚ)⁻¹) * derivative (goodSeven (p.comp t) (q.comp t)) := by
  simp only [bonus, mul_comp, C_comp, t_derivative, sub_comp, add_comp,
    pow_comp, X_comp, goodSeven, one_div, sub_sub_eq_add_sub]
  congr 2
  ring

theorem bonus_lower (hp : decode j = top (p.comp t)) (hq : decode k = top (q.comp t))
    (hpos : Pos (goodSeven (p.comp t) (q.comp t))) :
    Lower ((7 : ℚ)⁻¹ • decode (deriv (sevenRows extendedX j k))) ((bonus p q).comp t) := by
  rw [bonus_comp]
  exact Lower.scale_by (by norm_num) (Lower.of_exact hpos (exact_seven hp hq)).diff

def additions : ℚ[X] := 2 * bonus H₁ B₁ + 4 * bonus H₂ B₂

theorem additions_lower :
    Lower ((7 : ℚ)⁻¹ • decode (extraNumerator extendedX)) (additions.comp t) := by
  have h := ((bonus_lower exact_H₁ exact_B₁ first_pos).scale_by
    (by norm_num : (0 : ℚ) ≤ 2)).add ((bonus_lower exact_H₂ exact_B₂ second_pos).scale_by
    (by norm_num : (0 : ℚ) ≤ 4))
  simp only [extraNumerator, decode_add, decode_scale, Int.cast_ofNat, additions, add_comp,
    mul_comp, ofNat_comp, Nat.cast_ofNat, smul_add, smul_comm (7 : ℚ)⁻¹]
  simpa only [map_ofNat] using h

end Certificate

end Unity.Marked.Small
end
