module

public import UnityRelations.VariableDefs
public import UnityRelations.FieldAxesDegree
public import Mathlib.Data.Nat.Factorization.Induction
/-!
The primitive roots of squarefree order form a rational basis with sum ±1.
The same prime rows supply the independent families used for counting.
-/

@[expose] public section
noncomputable section

namespace Unity.Variable.BasisCount
open Finset Submodule Module Unity.FieldAxes

variable {n q : ℕ}

theorem nz_pow (hn : 0 < n) {x : ℂ} (hx : x ^ n = 1) : x ≠ 0 := by
  intro h
  rw [h, zero_pow hn.ne'] at hx
  exact zero_ne_one hx

/-- A full independent family of roots spans every root of that order. -/
theorem spans_roots {ι : Type} [Fintype ι] {v : ι → ℂ}
    (hn : 0 < n) (hc : Fintype.card ι = n.totient)
    (hr : ∀ i, v i ^ n = 1) (hi : LinearIndependent ℚ v)
    {x : ℂ} (hx : x ^ n = 1) : x ∈ span ℚ (Set.range v) := by
  let V := (F n).toSubalgebra.toSubmodule
  have hf : finrank ℚ V = n.totient := finrank_F hn
  let _ : FiniteDimensional ℚ V := .of_finrank_pos (hf.symm ▸ Nat.totient_pos.mpr hn)
  have he : span ℚ (Set.range v) = V := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact mem_F (hr i)
    · rw [hf, finrank_span_eq_card hi, hc]
  rw [he]
  exact mem_F hx

/-- The nonconstant prime rows are independent even over the lower field. -/
structure Rows (n q : ℕ) where
  a : Fin (q - 1) → ℂ
  prim : ∀ i, IsPrimitiveRoot (a i) q
  ind : LinearIndependent (F n) a
  total : ∑ i, a i = -1

theorem rows_exist (hn : 0 < n) (hq : q.Prime) (hcop : n.Coprime q) :
    Nonempty (Rows n q) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq.ne_zero
  have hd : (minpoly (F n) z).natDegree = q - 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
    have hr := relative_degree (E := ⊥) (c := n) (M := n.lcm q)
      (by simp) hn hq.pos (dvd_refl n) (dvd_refl _) hz
    rw [K, bot_sup_eq, hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.totient_prime hq] at hr
    exact hr
  let a := fun i : Fin (q - 1) => z ^ (i.val + 1)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    refine hz.pow_of_coprime _ (hq.coprime_iff_not_dvd.mpr ?_).symm
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)
  · have hp : LinearIndependent (F n) (fun i : Fin (q - 1) => z ^ i.val) := by
      rw [← hd]
      exact linearIndependent_pow z
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hp c
    apply mul_right_cancel₀ (hz.ne_zero hq.ne_zero)
    rw [zero_mul, Finset.sum_mul]
    simpa only [a, pow_succ, smul_mul_assoc] using hc
  · have h : ∑ i : Fin ((q - 1) + 1), z ^ i.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => z ^ i), Nat.sub_add_cancel hq.one_lt.le]
      exact hz.geom_sum_eq_zero hq.one_lt
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, Fin.val_succ] at h
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

theorem row_order (hcop : n.Coprime q) {r x : ℂ} (hr : IsPrimitiveRoot r q)
    (hx : x ^ n = 1) {l : ℕ} (hl : (r * x) ^ l = 1) : q ∣ l := by
  apply (hr.pow_of_coprime n hcop).dvd_of_pow_eq_one
  have h : ((r * x) ^ n) ^ l = 1 := by rw [pow_right_comm, hl, one_pow]
  rwa [mul_pow, hx, mul_one] at h

theorem row_primitive (hcop : n.Coprime q) {r x : ℂ} (hr : IsPrimitiveRoot r q)
    (hx : IsPrimitiveRoot x n) : IsPrimitiveRoot (r * x) (n * q) := by
  constructor
  · rw [mul_pow, (hr.pow_eq_one_iff_dvd _).mpr (Nat.dvd_mul_left _ _),
      (hx.pow_eq_one_iff_dvd _).mpr (Nat.dvd_mul_right _ _), mul_one]
  · intro l hl
    exact hcop.mul_dvd_of_dvd_of_dvd (row_order hcop.symm hx hr.pow_eq_one
      (by rw [mul_comm]; exact hl)) (row_order hcop hr hx.pow_eq_one hl)

theorem row_root {r x : ℂ} (hr : IsPrimitiveRoot r q) (hx : x ^ n = 1) :
    (r * x) ^ (n * q) = 1 := by
  rw [pow_mul, mul_pow, hx, mul_one, pow_right_comm, hr.pow_eq_one, one_pow]

theorem Rows.indep (T : Rows n q) {ι : Type} [Fintype ι] {x : ι → ℂ}
    (hx : ∀ i, x i ^ n = 1) (hi : LinearIndependent ℚ x) :
    LinearIndependent ℚ (fun p : Fin (q - 1) × ι => T.a p.1 * x p.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let y : Fin (q - 1) → F n := fun j => ∑ i, c (j,i) • (⟨x i, mem_F (hx i)⟩ : F n)
  have he (j) : (y j : ℂ) = ∑ i, c (j,i) • x i := by
    simp [y]
  have hs : ∑ j, y j • T.a j = 0 := by
    rw [Fintype.sum_prod_type] at hc
    simpa only [IntermediateField.smul_def, smul_eq_mul, he, Finset.sum_mul, smul_mul_assoc,
      mul_comm (x _)] using hc
  rintro ⟨j, i⟩
  apply Fintype.linearIndependent_iff.mp hi (fun k => c (j,k)) _ i
  rw [← he, Fintype.linearIndependent_iff.mp T.ind y hs j]
  rfl

structure Seed (n : ℕ) where
  c : Fin n.totient → ℂ
  prim : ∀ i, IsPrimitiveRoot (c i) n
  ind : LinearIndependent ℚ c
  total : (∑ i, c i) = 1 ∨ (∑ i, c i) = -1

theorem seed_exists (hsq : Squarefree n) : Nonempty (Seed n) := by
  induction n using induction_on_primes with
  | zero => exact (hsq.ne_zero rfl).elim
  | one =>
    refine ⟨fun _ => 1, fun _ => IsPrimitiveRoot.one, ?_, Or.inl ?_⟩
    · rw [Nat.totient_one]
      apply Fintype.linearIndependent_iff.mpr
      intro g hg i
      simpa only [Fin.sum_univ_one, Rat.smul_def, mul_one, Rat.cast_eq_zero,
        Subsingleton.elim i 0] using hg
    · rw [Nat.totient_one, Fin.sum_univ_one]
  | prime_mul q n hq ih =>
    rw [Nat.mul_comm] at hsq ⊢
    obtain ⟨hcop, hn, _⟩ := Nat.squarefree_mul_iff.mp hsq
    obtain ⟨C⟩ := ih hn
    obtain ⟨T⟩ := rows_exist (Nat.pos_of_ne_zero hn.ne_zero) hq hcop
    let e := (Fintype.equivFinOfCardEq (α := Fin (q - 1) × Fin n.totient)
      (n := (n * q).totient) (by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Nat.totient_mul hcop, Nat.totient_prime hq, Nat.mul_comm])).symm
    let f := fun p : Fin (q - 1) × Fin n.totient => T.a p.1 * C.c p.2
    refine ⟨f ∘ e, fun _ => row_primitive hcop (T.prim _) (C.prim _),
      (T.indep (fun i => (C.prim i).pow_eq_one) C.ind).comp e e.injective, ?_⟩
    rw [Function.comp_def, Equiv.sum_comp e f, Fintype.sum_prod_type]
    simp only [f, ← Finset.mul_sum, ← Finset.sum_mul, T.total]
    rcases C.total with h | h <;> simp [h]

end Unity.Variable.BasisCount
