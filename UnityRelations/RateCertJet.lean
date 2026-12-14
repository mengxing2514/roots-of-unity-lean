module

public import UnityRelations.MarkedDefs

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

/-! The integer jet algorithm from RootRelations §CountingCertificate,
ported to the present toolchain. Each coefficient has denominator
100000 raised to a common exponent. Only the extended table is needed. -/
namespace Certificate

def scale : ℤ := 100000

structure Jet where
  e : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

/-- The three integer numerators of a five-place row. -/
def row (a b c : ℤ) : Jet := ⟨1,a,b,c⟩

def liftTo (j : Jet) (d : ℕ) : Jet :=
  let f := scale ^ (d-j.e)
  ⟨d,j.a*f,j.b*f,j.c*f⟩

def addJet (j k : Jet) : Jet :=
  let d := max j.e k.e
  let x := liftTo j d
  let y := liftTo k d
  ⟨d,x.a+y.a,x.b+y.b,x.c+y.c⟩

def scaleJet (d : ℤ) (j : Jet) : Jet := ⟨j.e,d*j.a,d*j.b,d*j.c⟩

def subJet (j k : Jet) : Jet := addJet j (scaleJet (-1) k)

def mulJet (j k : Jet) : Jet :=
  ⟨j.e+k.e, j.a*k.a, j.b*k.a+j.a*k.b, j.c*k.a+j.b*k.b+j.a*k.c⟩

def powJet (j : Jet) : ℕ → Jet
  | 0 => ⟨0,1,0,0⟩
  | n+1 => mulJet (powJet j n) j

def deriv (j : Jet) : Jet := ⟨j.e,j.b,2*j.c,0⟩

/-- Divide by d and round down to five decimal places in a single operation. -/
def floorJet (d : ℤ) (j : Jet) : Jet :=
  let q := d * scale^j.e
  row (j.a*scale / q) (j.b*scale / q) (j.c*scale / q)

def seriesA (x : Jet) : Jet := addJet x (powJet x 2)

def typeH₁ (x : Jet) : Jet :=
  let A := seriesA x
  addJet (addJet (powJet A 2) (powJet A 3))
    (scaleJet 2 (mulJet (subJet (powJet A 2) (powJet x 4))
                        (subJet (powJet A 3) (powJet x 6))))

def typeB₁ (x : Jet) : Jet :=
  let A := seriesA x
  addJet (powJet A 2)
    (scaleJet 4 (mulJet (powJet x 3) (subJet (powJet A 3) (powJet x 6))))

def typeH₂ (x : Jet) : Jet :=
  let A := seriesA x
  addJet (powJet A 2) (scaleJet 2 (powJet A 4))

def typeB₂ (x : Jet) : Jet :=
  let A := seriesA x
  addJet (powJet A 2) (scaleJet 2 (mulJet (powJet x 2) (powJet A 3)))

def sevenRows (x H B : Jet) : Jet :=
  let X₂ := powJet x 2
  subJet (subJet (powJet H 7) (powJet (subJet H X₂) 7))
         (subJet (powJet B 7) (powJet (subJet B X₂) 7))

/-- This is 2T₁' + 4T₂', before division by seven. -/
def extraNumerator (x : Jet) : Jet :=
  addJet (scaleJet 2 (deriv (sevenRows x (typeH₁ x) (typeB₁ x))))
         (scaleJet 4 (deriv (sevenRows x (typeH₂ x) (typeB₂ x))))

def markedUpdate (x F : Jet) (p : ℕ) : Jet :=
  addJet F (mulJet (deriv F)
    (subJet (powJet F (p-1)) (powJet (subJet F x) (p-1))))

def nextRow (extra : Bool) (x F : Jet) (p : ℕ) : Jet :=
  let H := markedUpdate x F p
  if extra && p == 7 then
    floorJet 7 (addJet (scaleJet 7 H) (extraNumerator x))
  else floorJet 1 H

def extendedX := row 33898 100000 0

def table (extra : Bool) (x F : Jet) : List ℕ → List (ℕ × Jet)
  | [] => []
  | p :: ps => (p,nextRow extra x F p) :: table extra x (nextRow extra x F p) ps

def run (extra : Bool) (x F : Jet) : List ℕ → Jet
  | [] => F
  | p :: ps => run extra x (nextRow extra x F p) ps

/-! The following identities relate the integer implementation to exact
rational jet operations. They do not require nonnegative coefficients. -/

def decode (j : Jet) : ℚ × ℚ × ℚ :=
  ((j.a:ℚ)/(scale:ℚ)^j.e, (j.b:ℚ)/(scale:ℚ)^j.e, (j.c:ℚ)/(scale:ℚ)^j.e)

private theorem lift_exact (a : ℤ) {e d : ℕ} (h : e ≤ d) :
    (↑(a * scale^(d-e)) : ℚ) / (scale:ℚ)^d = (a:ℚ) / (scale:ℚ)^e := by
  have hs : (scale:ℚ) ≠ 0 := by norm_num [scale]
  push_cast
  rw [show (scale:ℚ)^d = (scale:ℚ)^e * (scale:ℚ)^(d-e)
      by rw [← pow_add,Nat.add_sub_of_le h]]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hs)

theorem decode_lift (j : Jet) {d : ℕ} (hd : j.e ≤ d) :
    decode (liftTo j d) = decode j := by
  simp only [decode, liftTo, lift_exact _ hd]

theorem decode_add (j k : Jet) :
    decode (addJet j k) = decode j + decode k := by
  have h (d : ℕ) :
      decode ⟨d,(liftTo j d).a+(liftTo k d).a,
        (liftTo j d).b+(liftTo k d).b,(liftTo j d).c+(liftTo k d).c⟩ =
      decode (liftTo j d) + decode (liftTo k d) := by
    simp only [decode,liftTo,Int.cast_add,add_div,Prod.mk_add_mk]
  exact (h _).trans (by rw [decode_lift j (le_max_left _ _), decode_lift k (le_max_right _ _)])

theorem decode_scale (d : ℤ) (j : Jet) :
    decode (scaleJet d j) = (d:ℚ) • decode j := by
  simp only [decode,scaleJet,Int.cast_mul,Prod.smul_mk,smul_eq_mul,mul_div_assoc]

theorem decode_sub (j k : Jet) : decode (subJet j k) = decode j - decode k := by
  simp [subJet,decode_add,decode_scale,sub_eq_add_neg]

theorem decode_mul (j k : Jet) :
    decode (mulJet j k) =
      ((decode j).1 * (decode k).1,
       (decode j).2.1 * (decode k).1 + (decode j).1 * (decode k).2.1,
       (decode j).2.2 * (decode k).1 + (decode j).2.1 * (decode k).2.1 +
       (decode j).1 * (decode k).2.2) := by
  simp only [decode,mulJet,pow_add,Int.cast_add,Int.cast_mul,div_mul_div_comm,add_div]

theorem decode_deriv (j : Jet) : decode (deriv j) =
    ((decode j).2.1, 2*(decode j).2.2, 0) := by
  simp [decode,deriv,mul_div_assoc]


private theorem floor_le (a : ℤ) (e : ℕ) {d : ℤ} (hd : 0 < d) :
    ((a * scale / (d * scale ^ e) : ℤ) : ℚ) / scale ≤ (a : ℚ) / (scale : ℚ) ^ e / d := by
  have hs : 0 < scale := by decide
  have hs' : 0 < (scale : ℚ) := by exact_mod_cast hs
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have h : (a * scale / (d * scale ^ e) : ℤ) * (d * scale ^ e) ≤ a * scale :=
    Int.ediv_mul_le _ (by positivity)
  have h' : ((a * scale / (d * scale ^ e) : ℤ) : ℚ) * ((d : ℚ) * scale ^ e) ≤
      (a : ℚ) * scale := by exact_mod_cast h
  rw [le_div_iff₀ hd', div_mul_eq_mul_div, div_le_div_iff₀ hs' (pow_pos hs' _)]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h'

theorem floorJet_le (j : Jet) {d : ℤ} (hd : 0 < d) :
    decode (floorJet d j) ≤ ((d : ℚ)⁻¹) • decode j := by
  simp only [decode, floorJet, row, pow_one, Prod.smul_mk, smul_eq_mul, inv_mul_eq_div]
  exact ⟨floor_le _ _ hd, floor_le _ _ hd, floor_le _ _ hd⟩

section Values
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem extended_3 :
    nextRow true extendedX extendedX 3 = row 45388 167796 100000 := by decide +kernel

theorem extended_5 :
    nextRow true extendedX (row 45388 167796 100000) 5 = row 52479 280863 864275 := by decide +kernel

theorem extended_7 :
    nextRow true extendedX (row 52479 280863 864275) 7 = row 59685 593389 5100332 := by decide +kernel

theorem extended_11 :
    nextRow true extendedX (row 59685 593389 5100332) 11 = row 63088 990172 28951107 := by decide +kernel

theorem extended_13 :
    nextRow true extendedX (row 63088 990172 28951107) 13 = row 67023 1961524 157936695 := by decide +kernel

theorem extended_17 :
    nextRow true extendedX (row 67023 1961524 157936695) 17 = row 70275 4008073 860035363 := by decide +kernel

theorem extended_19 :
    nextRow true extendedX (row 70275 4008073 860035363) 19 = row 77279 14204252 8974473548 := by decide +kernel

theorem extended_23 :
    nextRow true extendedX (row 77279 14204252 8974473548) 23 = row 126230 274008271 766198210105 := by decide +kernel

def extendedPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

theorem extended_table :
    table true extendedX extendedX extendedPrimes =
      [(3, row 45388 167796 100000),
       (5, row 52479 280863 864275),
       (7, row 59685 593389 5100332),
       (11, row 63088 990172 28951107),
       (13, row 67023 1961524 157936695),
       (17, row 70275 4008073 860035363),
       (19, row 77279 14204252 8974473548),
       (23, row 126230 274008271 766198210105)] := by
  simp only [table, extendedPrimes, extended_3, extended_5, extended_7, extended_11, extended_13, extended_17, extended_19, extended_23]

theorem extended_final :
    run true extendedX extendedX extendedPrimes = (row 126230 274008271 766198210105) := by
  simp only [run, extendedPrimes, extended_3, extended_5, extended_7, extended_11, extended_13, extended_17, extended_19, extended_23]

end Values

def value (j : Jet) : ℚ := (j.a:ℚ) / (scale:ℚ)^j.e

/-- Every row remains at least X in all three coefficients. -/
def dominates (j k : Jet) : Bool :=
  decide (j.e = k.e ∧ k.a ≤ j.a ∧ k.b ≤ j.b ∧ k.c ≤ j.c)

theorem extended_dominates :
    (table true extendedX extendedX extendedPrimes).all (fun r => dominates r.2 extendedX) = true := by
  rw [extended_table]
  decide +kernel

theorem certificate_59 :
    value extendedX < 20/59 ∧
    value (run true extendedX extendedX extendedPrimes) = 126230/100000 ∧
    1 < value (run true extendedX extendedX extendedPrimes) := by
  rw [extended_final]
  norm_num [value,extendedX,row,scale]

end Certificate

end Unity.Marked.Small
end
