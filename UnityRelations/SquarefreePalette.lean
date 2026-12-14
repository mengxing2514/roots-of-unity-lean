module

public import UnityRelations.ColourGlue
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Polynomial
open scoped BigOperators

namespace Unity.SquarefreePalette

open Colouring13

noncomputable section

def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

theorem rad_squarefree (m : ℕ) : Squarefree (rad m) :=
  Nat.squarefree_prod_primeFactors m

theorem rad_pos (m : ℕ) : 0 < rad m :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

theorem totient_split (m : ℕ) : m.totient = (m / rad m) * (rad m).totient := by
  nth_rw 1 [Nat.totient_eq_div_primeFactors_mul]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, show (rad m).primeFactors = m.primeFactors from
      Nat.primeFactors_prod_primeFactors m, show ∏ p ∈ m.primeFactors, p = rad m from rfl,
      Nat.div_self (rad_pos m), one_mul]

theorem split_order {m : ℕ} (_hm : 0 < m) : m = (m / rad m) * rad m := by
  exact (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)).symm

private theorem minpoly_degree {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : IsPrimitiveRoot w m) :
    (minpoly ℚ w).natDegree = m.totient := by
  have _ : NeZero (m : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  rw [← hw.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm),
    Polynomial.natDegree_cyclotomic]

/-- Primitive powers and the powers of the radical root give a rectangular
block of rationally independent complex numbers. -/
theorem short_grid (m : ℕ) (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    LinearIndependent ℚ fun ij : Fin (rad m).totient × Fin (m / rad m) =>
      z ^ (ij.2 : ℕ) * (z ^ (m / rad m)) ^ (ij.1 : ℕ) := by
  let A := m / rad m
  have hdeg : (minpoly ℚ z).natDegree = (rad m).totient * A := by
    rw [minpoly_degree hm hz, totient_split m, mul_comm]
  let f : Fin (rad m).totient × Fin A ≃ Fin (minpoly ℚ z).natDegree :=
    finProdFinEquiv.trans (finCongr hdeg.symm)
  have hl := (linearIndependent_pow (K := ℚ) z).comp f f.injective
  convert hl using 1
  funext ij
  change z ^ (ij.2 : ℕ) * (z^A) ^ (ij.1 : ℕ) = z ^ (ij.2.val + A*ij.1.val)
  rw [pow_add, pow_mul]

/-- Every nonnegative power of the radical root is in its short rational
power span. -/
theorem pow_mem_short {r : ℕ} (hr : 0 < r) {w : ℂ} (hw : IsPrimitiveRoot w r) (t : ℕ) :
    w^t ∈ Submodule.span ℚ (Set.range fun j : Fin r.totient => w ^ (j : ℕ)) := by
  have hi : IsIntegral ℚ w := IsIntegral.of_pow hr (hw.pow_eq_one ▸ isIntegral_one)
  have h := hi.mem_span_pow (y := w^t) ⟨X^t,by simp⟩
  rwa [minpoly_degree hr hw] at h

/-- Cancellation between different radical cosets splits over ℚ exactly,
without making the coloring depend on the outside exponent. -/
theorem row_split (m : ℕ) (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (u : Fin (m / rad m) → ℂ)
    (hu : ∀ i, u i ∈ Submodule.span ℚ
      (Set.range fun j : Fin (rad m).totient => (z ^ (m / rad m)) ^ (j : ℕ)))
    (hs : (∑ i : Fin (m / rad m), z ^ (i : ℕ) * u i) = 0) : ∀ i, u i = 0 := by
  have hx (i : Fin (m/rad m)) :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hu i)
  choose a ha using hx
  let c (ji : Fin (rad m).totient × Fin (m/rad m)) : ℚ := a ji.2 ji.1
  have hlin := Fintype.linearIndependent_iff.mp (short_grid m hm hz)
  have hh : (∑ ji : Fin (rad m).totient × Fin (m/rad m),
      c ji • (z^(ji.2:ℕ)*(z^(m/rad m))^(ji.1:ℕ))) = 0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ = ∑ i : Fin (m/rad m), z^(i:ℕ) *
          (∑ j : Fin (rad m).totient, a i j • (z^(m/rad m))^(j:ℕ)) := by
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        simp [c, Algebra.smul_def, mul_left_comm]
      _ = 0 := by simp_rw [ha]; exact hs
  intro i
  rw [← ha i]
  apply sum_eq_zero
  intro j _
  simp [show a i j = 0 from hlin c hh (j,i)]

/-- A bounded palette in an explicit primitive-power enumeration. -/
def Indexed (m H q : ℕ) (z : ℂ) : Prop :=
  ∃ color : Fin m → Fin q, ∀ t (c : Fin m → ℤ),
    (∀ i, |c i| ≤ (H : ℤ)) →
    (∀ i, color i ≠ t → c i = 0) →
    (∑ i : Fin m, (c i : ℂ)*z^(i : ℕ)) = 0 → ∀ i, c i = 0

private def powerRoot {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : IsPrimitiveRoot z m) (i : Fin m) : Root :=
  ⟨z^(i : ℕ), ⟨m,hm,by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]⟩⟩

private theorem powerRoot_injective {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : IsPrimitiveRoot z m) : Function.Injective (powerRoot hm hz) := by
  intro i j h
  exact Fin.ext (hz.pow_inj i.isLt j.isLt (congrArg Subtype.val h))

/-- Passage from the mathematical palette on actual roots to an indexed
palette. This only transports finite supports. -/
theorem indexed_of_palette {m H q : ℕ} (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (h : ∃ color : Root → Fin q,
      ∀ t, Independent H {w | (w : ℂ)^m = 1 ∧ color w = t}) :
    Indexed m H q z := by
  classical
  obtain ⟨color,hcol⟩ := h
  let e : Fin m ↪ Root := ⟨powerRoot hm hz,powerRoot_injective hm hz⟩
  refine ⟨color ∘ e,?_⟩
  intro t a ha hs hsum i
  by_cases hi : color (e i) = t
  · let I : Finset (Fin m) := univ.filter (fun i => color (e i) = t)
    let T := I.map e
    let b := Function.extend e a (fun _ => 0)
    have hb (j : Fin m) : b (e j) = a j := e.injective.extend_apply a (fun _ => 0) j
    have hT : (↑T : Set Root) ⊆ {w | (w : ℂ)^m = 1 ∧ color w = t} := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      refine ⟨?_,(mem_filter.mp hj).2⟩
      change (z^(j:ℕ))^m = 1
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hbH : ∀ w ∈ T, |b w| ≤ (H : ℤ) := by
      intro w hw
      obtain ⟨j,_,rfl⟩ := mem_map.mp hw
      rw [hb]
      exact ha j
    have hzero : (∑ w ∈ T, (b w : ℂ)*(w : ℂ)) = 0 := by
      rw [sum_map]
      simp only [hb]
      change (∑ j ∈ I,(a j : ℂ)*z^(j : ℕ)) = 0
      unfold I
      rw [sum_filter]
      calc
        _ = ∑ j : Fin m, (a j : ℂ)*z^(j : ℕ) := by
          apply sum_congr rfl
          intro j _
          by_cases hc : color (e j) = t
          · simp [hc]
          · simp [hc,hs j hc]
        _ = 0 := hsum
    have he := hcol t T hT b hbH hzero (e i)
      (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
    exact hb i ▸ he
  · exact hs i hi

/-- Passage back to a mathematical palette on actual roots of order dividing m. -/
theorem palette_of_indexed {m H q : ℕ} (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (hc : Indexed m H q z) :
    ∃ color : Root → Fin q,
      ∀ t, Independent H {w | (w : ℂ)^m = 1 ∧ color w = t} := by
  classical
  have _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨color,hcol⟩ := hc
  let e : Fin m ↪ Root := ⟨powerRoot hm hz,powerRoot_injective hm hz⟩
  let idx := Function.invFun e
  have he (w : Root) (hw : (w : ℂ)^m = 1) : e (idx w) = w := by
    apply Function.invFun_eq
    obtain ⟨i,hi,hei⟩ := hz.eq_pow_of_pow_eq_one hw
    exact ⟨⟨i,hi⟩,Subtype.ext hei⟩
  have hei : Function.LeftInverse idx e := Function.leftInverse_invFun e.injective
  refine ⟨color ∘ idx,?_⟩
  intro t T hT a ha hzero x hx
  let u (i : Fin m) : ℤ := if e i ∈ T then a (e i) else 0
  have hu (i : Fin m) : |u i| ≤ (H : ℤ) := by
    by_cases hi : e i ∈ T
    · simpa [u,hi] using ha (e i) hi
    · simp [u,hi]
  have hmiss (i : Fin m) (hi : color i ≠ t) : u i = 0 := by
    by_cases h : e i ∈ T
    · exact (hi (by simpa [Function.comp_apply,hei i] using (hT h).2)).elim
    · simp [u,h]
  have hinj : Set.InjOn idx (↑T : Set Root) := by
    intro x hx y hy h
    exact (he x (hT hx).1).symm.trans ((congrArg e h).trans (he y (hT hy).1))
  have hI : (univ.filter fun i : Fin m => e i ∈ T) = T.image idx := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hi
      exact ⟨e i,hi,hei i⟩
    · rintro ⟨w,hw,rfl⟩
      simpa only [he w (hT hw).1] using hw
  have hsum : (∑ i : Fin m, (u i : ℂ)*z^(i : ℕ)) = 0 := by
    calc
      _ = ∑ i : Fin m, if e i ∈ T then (a (e i) : ℂ)*(e i : ℂ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : e i ∈ T <;> simp [u,hi]
        exact Or.inl rfl
      _ = ∑ i ∈ univ.filter (fun i => e i ∈ T), (a (e i) : ℂ)*(e i : ℂ) := by
        rw [sum_filter]
      _ = ∑ w ∈ T, (a w : ℂ)*(w : ℂ) := by
        rw [hI,sum_image hinj]
        apply sum_congr rfl
        intro w hw
        rw [he w (hT hw).1]
      _ = 0 := hzero
  have hh := hcol t u hu hmiss hsum (idx x)
  simpa [u,he x (hT hx).1,hx] using hh

/-- Reuse the squarefree palette independently in every coset. -/
theorem lift_indexed {m H q : ℕ} (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (hc : Indexed (rad m) H q (z^(m/rad m))) : Indexed m H q z := by
  classical
  let r := rad m
  let A := m/r
  let w := z^A
  have hw : IsPrimitiveRoot w r := IsPrimitiveRoot.pow hm hz (split_order hm)
  have hr : 0 < r := rad_pos m
  let e : Fin r × Fin A ≃ Fin m :=
    finProdFinEquiv.trans (finCongr ((split_order hm).trans (mul_comm _ _)).symm)
  have he (j : Fin r) (i : Fin A) : z^(e (j,i) : ℕ) = z^(i:ℕ)*w^(j:ℕ) := by
    change z^(i.val + A*j.val) = z^(i:ℕ)*(z^A)^(j:ℕ)
    rw [pow_add,pow_mul]
  obtain ⟨color,hcol⟩ := hc
  refine ⟨fun a => color (e.symm a).1,?_⟩
  intro t a ha hmiss hzsum l
  let u (i : Fin A) : ℂ := ∑ j : Fin r, (a (e (j,i)) : ℂ)*w^(j:ℕ)
  have hu (i : Fin A) : u i ∈ Submodule.span ℚ
      (Set.range fun j : Fin r.totient => w^(j:ℕ)) := by
    unfold u
    apply Submodule.sum_mem
    intro j _
    have hv := pow_mem_short hr hw (j:ℕ)
    have hs := Submodule.smul_mem _ (a (e (j,i)) : ℚ) hv
    simpa [Algebra.smul_def] using hs
  have hsum : (∑ i : Fin A,z^(i:ℕ)*u i) = 0 := by
    have heq := Equiv.sum_comp e (fun d : Fin m => (a d : ℂ)*z^(d:ℕ))
    rw [hzsum,Fintype.sum_prod_type,sum_comm] at heq
    calc
      _ = ∑ i : Fin A, ∑ j : Fin r, (a (e (j,i)) : ℂ)*z^(e (j,i):ℕ) := by
        apply sum_congr rfl
        intro i _
        unfold u
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [he]
        ring
      _ = 0 := heq
  have hu0 := row_split m hm hz u hu hsum
  let j := (e.symm l).1
  let i := (e.symm l).2
  have heq : e (j,i) = l := e.apply_symm_apply l
  have hm' (j₀ : Fin r) (hn : color j₀ ≠ t) : a (e (j₀,i)) = 0 := by
    apply hmiss
    simpa using hn
  have hz' : (∑ b : Fin r, (a (e (b,i)) : ℂ)*w^(b:ℕ)) = 0 := hu0 i
  exact heq ▸ hcol t (fun b => a (e (b,i))) (fun b => ha _) hm' hz' j

/-- Uniform coloring of squarefree cyclic groups suffices for all cyclic
groups, with exactly the same palette and coefficient height. -/
theorem all_orders_of_squarefree (H q : ℕ)
    (sq : ∀ m : ℕ, 0 < m → Squarefree m → ∃ color : Root → Fin q,
      ∀ t, Independent H {w | (w : ℂ)^m = 1 ∧ color w = t}) :
    Palette H q := by
  apply ColourGlue.palette_of_cyclic
  intro m hm
  let z := Complex.exp (2*Real.pi*Complex.I/m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hw : IsPrimitiveRoot (z^(m/rad m)) (rad m) :=
    IsPrimitiveRoot.pow hm hz (split_order hm)
  exact palette_of_indexed hm hz
    (lift_indexed hm hz
       (indexed_of_palette (rad_pos m) hw (sq (rad m) (rad_pos m) (rad_squarefree m))))

end
end Unity.SquarefreePalette
