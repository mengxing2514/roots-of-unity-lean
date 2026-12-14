module

public import UnityRelations.MarkedDefs
public import UnityRelations.CyclotomicSlice

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

/-! The power basis of a primitive thirtieth root. Integer coordinates let
us certify positive and negative subset claims without approximating roots. -/

/-- Coefficients in increasing order, from the constant term to degree seven. -/
structure Coord where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  deriving DecidableEq

namespace Coord

def zero : Coord := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def add (u v : Coord) : Coord :=
  ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d,
   u.e + v.e, u.f + v.f, u.g + v.g, u.h + v.h⟩

def step (u : Coord) : Coord :=
  ⟨-u.h, u.a - u.h, u.b, u.c + u.h, u.d + u.h, u.e + u.h, u.f, u.g - u.h⟩

def ev (z : ℂ) (u : Coord) : ℂ :=
  u.a + u.b * z + u.c * z ^ 2 + u.d * z ^ 3 + u.e * z ^ 4 +
    u.f * z ^ 5 + u.g * z ^ 6 + u.h * z ^ 7

theorem ev_zero (z : ℂ) : ev z zero = 0 := by simp [ev, zero]

theorem ev_add (z : ℂ) (u v : Coord) : ev z (add u v) = ev z u + ev z v := by
  simp only [ev, add, Int.cast_add]
  ring

variable {z : ℂ} (hz : IsPrimitiveRoot z 30)

private theorem cyclo (hz : IsPrimitiveRoot z 30) :
    z ^ 8 + z ^ 7 - z ^ 5 - z ^ 4 - z ^ 3 + z + 1 = 0 := by
  have aux (k : ℕ) (hk : ¬ 30 ∣ 2 * k) : z ^ k + 1 ≠ 0 := by
    intro h
    apply hk
    rw [← hz.pow_eq_one_iff_dvd, mul_comm, pow_mul]
    linear_combination (z ^ k - 1) * h
  have h15 : z ^ 15 + 1 = 0 := by
    have H : (z ^ 15 - 1) * (z ^ 15 + 1) = 0 := by
      linear_combination hz.pow_eq_one
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr
      (mt (hz.pow_eq_one_iff_dvd 15).mp (by decide)))
  have h2 : z ^ 2 - z + 1 ≠ 0 := by
    intro h
    apply aux 3 (by decide)
    linear_combination (z + 1) * h
  have H : (z ^ 8 + z ^ 7 - z ^ 5 - z ^ 4 - z ^ 3 + z + 1) *
      ((z ^ 2 - z + 1) * (z ^ 5 + 1)) = 0 := by
    linear_combination h15
  exact (mul_eq_zero.mp H).resolve_right (mul_ne_zero h2 (aux 5 (by decide)))

theorem ev_step (hz : IsPrimitiveRoot z 30) (u : Coord) : ev z (step u) = ev z u * z := by
  simp only [ev, step, Int.cast_neg, Int.cast_add, Int.cast_sub]
  linear_combination -(u.h : ℂ) * cyclo hz

private theorem li (hz : IsPrimitiveRoot z 30) :
    LinearIndependent ℤ (fun i : Fin 8 => z ^ i.val) := by
  have hdeg : (minpoly ℚ z).natDegree = 8 := by
    rw [← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by decide)),
      natDegree_cyclotomic]
    decide
  have H := linearIndependent_pow (K := ℚ) z
  rw [hdeg] at H
  exact H.restrict_scalars' ℤ

theorem ev_injective (hz : IsPrimitiveRoot z 30) : Function.Injective (ev z) := by
  intro u v huv
  let c : Fin 8 → ℤ :=
    ![u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d, u.e - v.e, u.f - v.f, u.g - v.g, u.h - v.h]
  have hsum : ∑ i : Fin 8, c i • z ^ i.val = 0 := by
    simp [Fin.sum_univ_succ, c, zsmul_eq_mul]
    unfold ev at huv
    linear_combination huv
  have hzero (i : Fin 8) : c i = 0 :=
    linearIndependent_iff'.mp (li hz) Finset.univ c hsum i (Finset.mem_univ _)
  have ha : u.a = v.a := sub_eq_zero.mp (hzero 0)
  have hb : u.b = v.b := sub_eq_zero.mp (hzero 1)
  have hc : u.c = v.c := sub_eq_zero.mp (hzero 2)
  have hd : u.d = v.d := sub_eq_zero.mp (hzero 3)
  have he : u.e = v.e := sub_eq_zero.mp (hzero 4)
  have hf : u.f = v.f := sub_eq_zero.mp (hzero 5)
  have hg : u.g = v.g := sub_eq_zero.mp (hzero 6)
  have hh : u.h = v.h := sub_eq_zero.mp (hzero 7)
  cases u
  cases v
  simp only [Coord.mk.injEq]
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh⟩

/-- A table of powers, checked against multiplication by the generator. -/
def power : ℕ → Coord
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  | 8 => ⟨-1, -1, 0, 1, 1, 1, 0, -1⟩
  | 9 => ⟨1, 0, -1, -1, 0, 0, 1, 1⟩
  | 10 => ⟨-1, 0, 0, 0, 0, 1, 0, 0⟩
  | 11 => ⟨0, -1, 0, 0, 0, 0, 1, 0⟩
  | 12 => ⟨0, 0, -1, 0, 0, 0, 0, 1⟩
  | 13 => ⟨-1, -1, 0, 0, 1, 1, 0, -1⟩
  | 14 => ⟨1, 0, -1, -1, -1, 0, 1, 1⟩
  | 15 => ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
  | 16 => ⟨0, -1, 0, 0, 0, 0, 0, 0⟩
  | 17 => ⟨0, 0, -1, 0, 0, 0, 0, 0⟩
  | 18 => ⟨0, 0, 0, -1, 0, 0, 0, 0⟩
  | 19 => ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
  | 20 => ⟨0, 0, 0, 0, 0, -1, 0, 0⟩
  | 21 => ⟨0, 0, 0, 0, 0, 0, -1, 0⟩
  | 22 => ⟨0, 0, 0, 0, 0, 0, 0, -1⟩
  | 23 => ⟨1, 1, 0, -1, -1, -1, 0, 1⟩
  | 24 => ⟨-1, 0, 1, 1, 0, 0, -1, -1⟩
  | 25 => ⟨1, 0, 0, 0, 0, -1, 0, 0⟩
  | 26 => ⟨0, 1, 0, 0, 0, 0, -1, 0⟩
  | 27 => ⟨0, 0, 1, 0, 0, 0, 0, -1⟩
  | 28 => ⟨1, 1, 0, 0, -1, -1, 0, 1⟩
  | 29 => ⟨-1, 0, 1, 1, 1, 0, -1, -1⟩
  | _ => zero

private theorem power_step : ∀ i : Fin 29, power (i.val + 1) = step (power i.val) := by
  decide +kernel

theorem ev_power (hz : IsPrimitiveRoot z 30) {n : ℕ} (hn : n < 30) :
    ev z (power n) = z ^ n := by
  induction n with
  | zero => simp [power, ev]
  | succ n ih =>
    have h : power (n + 1) = step (power n) := power_step ⟨n, by omega⟩
    rw [h, ev_step hz, ih (by omega), pow_succ]

end Coord

end Unity.Marked.Small
end
