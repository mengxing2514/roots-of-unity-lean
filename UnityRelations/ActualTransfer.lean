module

public import UnityRelations.AdjacentTests
public import UnityRelations.ColourTransfer

@[expose] public section

/-! The reserved-rectangle transfer on actual complex unit roots.
The low-coordinate tests are integral, vanish outside their boxes,
and separate all coefficients. There is no assumed tensor-field
embedding left in this statement. -/

namespace Unity.ActualTransfer

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

variable {P Q L : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  (n : P → ℕ) (m : Q → ℕ)

def opposite (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem opposite_ne (i : Fin 2) : opposite i ≠ i := by
  fin_cases i <;> decide

def colour (base : Digits n → Fin 2) (shift : L → Digits n) (label : Digits m → L) :
    Digits (Sum.elim n m) → Fin 2 :=
  fun x => let v := (CyclotomicProduct.joined n m).symm x
    base (v.1 - shift (label v.2))

theorem transfer (H : ℕ) (base : Digits n → Fin 2) (rect : Fin 2 → Set (Digits n))
    (shift : L → Digits n) (label : Digits m → L)
    (hp : ∀ p, (Sum.elim n m p + 1).Prime)
    (hco : ∀ p q, p ≠ q → (Sum.elim n m p + 1).Coprime (Sum.elim n m q + 1))
    (hind : ∀ i, LinearIndepOn ℚ (PrimeCycle.value n) {t | base t = i})
    (hrect : ∀ i, ∀ t ∈ rect i, base t = i)
    (hbox : ∀ i (j : BasisDigits n), ∃ s : L, ∀ t ∈ AdjacentTests.box n j, t - shift s ∈ rect i)
    (hhit : ColourTransfer.Hits (2 ^ Fintype.card P * H) (PrimeCycle.value m) label)
    (i : Fin 2) :
    ColourTransfer.BoundedIndependent H (PrimeCycle.value (Sum.elim n m))
      {x | colour n m base shift label x = i} := by
  intro c hc hout hz x
  let d (t : Digits n) (u : Digits m) := c (CyclotomicProduct.join n m (t,u))
  have hd : CyclotomicProduct.split n m d = c := by
    funext t
    exact congrArg c ((CyclotomicProduct.joined n m).right_inv t)
  have colour_join (t : Digits n) (u : Digits m) :
      colour n m base shift label (CyclotomicProduct.join n m (t,u)) = base (t - shift (label u)) := by
    change base (((CyclotomicProduct.joined n m).symm ((CyclotomicProduct.joined n m) (t,u))).1 -
      shift (label ((CyclotomicProduct.joined n m).symm ((CyclotomicProduct.joined n m) (t,u))).2)) = _
    rw [Equiv.symm_apply_apply]
  have htotal := CyclotomicProduct.total_split n m d
  rw [hd] at htotal
  have hjoint : (∑ t, ∑ u, (d t u : ℂ) * (PrimeCycle.value n t * PrimeCycle.value m u)) = 0 :=
    htotal.symm.trans (by simpa [PrimeCycle.total,Algebra.smul_def] using hz)
  have ht (j : BasisDigits n) (u : Digits m) : AdjacentTests.test n j (fun t => d t u) = 0 := by
    let b (u : Digits m) := AdjacentTests.test n j (fun t => d t u)
    have hb (u : Digits m) : |b u| ≤ ((2 ^ Fintype.card P * H : ℕ) : ℤ) :=
      AdjacentTests.height n j _ (fun t => hc (CyclotomicProduct.join n m (t,u)))
    have hrel := CyclotomicProduct.tested_relation n m d (fun a => AdjacentTests.w n j (short n a)) hp hco hjoint
    have hz' : ∑ u, (b u : ℚ) • PrimeCycle.value m u = 0 := by
      simpa only [Algebra.smul_def,b,AdjacentTests.test_expand, PrimeCycle.total,
        map_intCast] using hrel
    obtain ⟨l,hl⟩ := hbox (opposite i) j
    apply hhit.zero_of_missed b hb hz' l _ u
    intro u hu
    unfold b AdjacentTests.test
    apply sum_eq_zero
    intro t _
    by_cases ht : t ∈ AdjacentTests.box n j
    · have he : base (t - shift (label u)) = opposite i := by rw [hu]; exact hrect _ _ (hl t ht)
      have hh' : d t u = 0 := hout (CyclotomicProduct.join n m (t,u))
        (fun e => opposite_ne i (he.symm.trans ((colour_join t u).symm.trans e)))
      change AdjacentTests.w n j t * d t u = 0
      rw [hh',mul_zero]
    · rw [AdjacentTests.vanishes n j ht,zero_mul]
  have hlp : ∀ p, (n p + 1).Prime := fun p => hp (.inl p)
  have hlc : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1) :=
    fun p q hp => hco (.inl p) (.inl q) (Sum.inl_injective.ne hp)
  have hrow (u : Digits m) : PrimeCycle.total n (fun t => d t u) = 0 :=
    (CyclotomicRank.total_eq_zero_iff n hlp hlc _).mpr (AdjacentTests.separates n _ (fun j => ht j u))
  have hzero (t : Digits n) (u : Digits m) : d t u = 0 := by
    let s := shift (label u)
    let v := RelationAxes.translate n s (fun t => d t u)
    have ch (y : Digits n) (hy : y ∉ {y | base y = i}) : v y = 0 := by
      apply hout (CyclotomicProduct.join n m (y+s,u))
      change colour n m base shift label (CyclotomicProduct.join n m (y+s,u)) ≠ i
      rw [colour_join]
      simpa [s] using hy
    have hv : PrimeCycle.total n v = 0 := (RelationAxes.total_translate_iff n s _).mpr (hrow u)
    have hw := ColourTransfer.zero_on_independent_class (hind i) v ch
      (by simpa [Algebra.smul_def,PrimeCycle.total] using hv) (t - s)
    simpa [v,RelationAxes.translate] using hw
  exact (congrFun hd x).symm.trans (hzero _ _)

end
end Unity.ActualTransfer
