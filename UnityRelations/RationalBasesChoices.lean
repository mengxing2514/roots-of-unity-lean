module

public import UnityRelations.RationalBasesConnected
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
At every step we average over rotations of a full basis. A selected vector
together with one seed coordinate determines its whole preimage. This counts
ordered prefixes directly, with rows interleaved in arbitrary order.
-/

@[expose] public section
noncomputable section

namespace Unity.Variable.BasisCount
open Finset Submodule Module Unity.FieldAxes
open scoped Classical

variable {n q i : ℕ}

def roots (n : ℕ) : Finset ℂ :=
  univ.image (fun i : Fin n => Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ i.val)

theorem card_roots (hn : 0 < n) : (roots n).card = n := by
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  unfold roots
  rw [Finset.card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)

theorem mem_roots (hn : 0 < n) {x : ℂ} : x ∈ roots n ↔ x ^ n = 1 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hz := Complex.isPrimitiveRoot_exp n hn.ne'
  unfold roots
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    rw [pow_right_comm, hz.pow_eq_one, one_pow]
  · intro h
    obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one h
    exact mem_image.mpr ⟨⟨j, hj⟩, mem_univ _, he⟩

private theorem outside {ι : Type} [Fintype ι] {u : ι → ℂ} (hu : LinearIndependent ℚ u)
    (v : Fin i → ℂ) :
    Fintype.card ι - i ≤ #(univ.filter fun j => u j ∉ span ℚ (Set.range v)) := by
  let V := span ℚ (Set.range v)
  let S := univ.filter fun j => u j ∈ V
  let _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  have hs : S.card ≤ i := by
    have hle : span ℚ (Set.range (u ∘ (Subtype.val : S → ι))) ≤ V := by
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact (mem_filter.mp j.property).2
    have hr := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := ℚ) v)
    rw [finrank_span_eq_card (hu.comp _ Subtype.val_injective), Fintype.card_coe,
      Fintype.card_fin] at hr
    exact hr
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun j => u j ∈ V)
  rw [card_univ] at h
  change Fintype.card ι - i ≤ #(univ.filter fun j => u j ∉ V)
  unfold S at hs
  omega

private theorem row_unique (T : Rows n q) (hn : 0 < n) (j k : Fin (q - 1))
    {x y : ℂ} (hx : x ^ n = 1) (hy : y ^ n = 1) (h : T.a j * x = T.a k * y) :
    j = k := by
  let a : F n := ⟨x, mem_F hx⟩
  let b : F n := ⟨y, mem_F hy⟩
  have he : Fintype.linearCombination (F n) T.a (Pi.single j a) =
      Fintype.linearCombination (F n) T.a (Pi.single k b) := by
    rw [Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
      IntermediateField.smul_def, IntermediateField.smul_def, smul_eq_mul, smul_eq_mul,
      mul_comm _ (T.a j), mul_comm _ (T.a k)]
    exact h
  have hh := congrFun (T.ind.fintypeLinearCombination_injective he) j
  by_contra hj
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hj] at hh
  exact nz_pow hn hx (congrArg Subtype.val hh)

private theorem rotate (C : Seed n) (T : Rows n q) (hn : 0 < n)
    {r : ℂ} (hr : r ^ n = 1) :
    LinearIndependent ℚ (fun p : Fin (q - 1) × Fin n.totient =>
      T.a p.1 * (C.c p.2 * r)) := by
  apply T.indep (x := fun i => C.c i * r)
  · intro i
    rw [mul_pow, (C.prim i).pow_eq_one, hr, mul_one]
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp C.ind c
    apply mul_right_cancel₀ (nz_pow hn hr)
    rw [zero_mul, sum_mul]
    simpa only [smul_mul_assoc] using hc

theorem available (C : Seed n) (T : Rows n q) (hn : 0 < n) (hq : q.Prime)
    (v : Fin i → ℂ) :
    ∃ S : Finset ℂ, (((q - 1) * n.totient - i : ℕ) : ℝ) * ((n : ℝ) / n.totient) ≤ S.card ∧
      ∀ w ∈ S, T.Allowed w ∧ w ∉ span ℚ (Set.range v) := by
  let I := Fin (q - 1) × Fin n.totient
  let f (r : ℂ) (p : I) := T.a p.1 * (C.c p.2 * r)
  let A (r : ℂ) := univ.filter fun p : I => f r p ∉ span ℚ (Set.range v)
  let D : Finset (Σ _ : ℂ, I) := (roots n).sigma A
  let val := fun e : (Σ _ : ℂ, I) => f e.1 e.2
  let S := D.image val
  have hmul (r : ℂ) (hr : r ∈ roots n) (j : Fin n.totient) : (C.c j * r) ^ n = 1 := by
    rw [mul_pow, (C.prim j).pow_eq_one, (mem_roots hn).mp hr, mul_one]
  have hD : n * ((q - 1) * n.totient - i) ≤ D.card := by
    unfold D
    rw [card_sigma]
    calc
      _ = ∑ _r ∈ roots n, ((q - 1) * n.totient - i) := by
        rw [sum_const, smul_eq_mul, card_roots hn]
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        have h := outside (rotate C T hn ((mem_roots hn).mp hr)) v
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
        exact h
  have hs : D.card ≤ S.card * n.totient := by
    let g := fun e : (Σ _ : ℂ, I) => (val e, e.2.2)
    have hg : Set.MapsTo g D (↑(S ×ˢ (univ : Finset (Fin n.totient))) : Set _) :=
      fun e he => mem_product.mpr ⟨mem_image_of_mem val he, mem_univ _⟩
    have hi : Set.InjOn g D := by
      rintro ⟨r, j, a⟩ hr ⟨s, k, b⟩ hs he
      have hab : a = b := congrArg Prod.snd he
      subst b
      have h : T.a j * (C.c a * r) = T.a k * (C.c a * s) := congrArg Prod.fst he
      have hj := row_unique T hn j k (hmul r (mem_sigma.mp hr).1 a)
        (hmul s (mem_sigma.mp hs).1 a) h
      subst k
      have hrs := mul_left_cancel₀ ((C.prim a).ne_zero hn.ne')
        (mul_left_cancel₀ ((T.prim j).ne_zero hq.ne_zero) h)
      subst s
      rfl
    simpa only [card_product, card_univ, Fintype.card_fin] using card_le_card_of_injOn g hg hi
  refine ⟨S, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)), mul_comm]
    exact_mod_cast hD.trans hs
  · intro w hw
    obtain ⟨⟨r, j, a⟩, h, rfl⟩ := mem_image.mp hw
    obtain ⟨hr, hd⟩ := mem_sigma.mp h
    exact ⟨⟨j, C.c a * r, hmul r hr a, rfl⟩, (mem_filter.mp hd).2⟩

end Unity.Variable.BasisCount
