module

public import UnityRelations.CyclotomicRank
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-! A minimal vanishing relation through a fixed digit has no active prime
axis exceeding its support size. This removes dependence on the ambient
squarefree cyclic order. -/

namespace Unity.RelationAxes

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

abbrev Array := Digits n → ℤ

def mask (c : Array n) (S : Set (Digits n)) : Array n :=
  fun t => if t ∈ S then c t else 0

def Minimal (c : Array n) : Prop :=
  PrimeCycle.total n c = 0 ∧ c ≠ 0 ∧
    ∀ S : Set (Digits n), PrimeCycle.total n (mask n c S) = 0 →
      mask n c S = 0 ∨ mask n c S = c

def support (c : Array n) : Finset (Digits n) := univ.filter (fun t => c t ≠ 0)

theorem mem_support {c : Array n} {t : Digits n} : t ∈ support n c ↔ c t ≠ 0 := by
  simp [support]

omit [DecidableEq P] in
theorem value_add (t u : Digits n) :
    PrimeCycle.value n (t + u) = PrimeCycle.value n t * PrimeCycle.value n u := by
  unfold PrimeCycle.value
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [show (t + u) p = t p + u p by rfl, Fin.val_add]
  have hpw := pow_mod_orderOf (PrimeCycle.phase n p) ((t p).val + (u p).val)
  rw [← (PrimeCycle.phase_primitive n p).eq_orderOf, pow_add] at hpw
  exact hpw

def translate (u : Digits n) (c : Array n) : Array n := fun t => c (t + u)

omit [Fintype P] [DecidableEq P] in
theorem translate_cancel (u : Digits n) (c : Array n) :
    translate n (-u) (translate n u c) = c := by
  funext t
  simp [translate, add_assoc]

theorem total_translate_iff (u : Digits n) (c : Array n) :
    PrimeCycle.total n (translate n u c) = 0 ↔ PrimeCycle.total n c = 0 := by
  have h : PrimeCycle.total n (translate n u c) * PrimeCycle.value n u = PrimeCycle.total n c := by
    simp only [PrimeCycle.total, translate, sum_mul, mul_assoc, ← value_add n]
    exact Equiv.sum_comp (Equiv.addRight u) (fun t => (c t : ℂ) * PrimeCycle.value n t)
  rw [← h, mul_eq_zero]
  exact (or_iff_left (PrimeCycle.root n u).property.ne_zero).symm

theorem minimal_translate {c : Array n} (hc : Minimal n c) (u : Digits n) :
    Minimal n (translate n u c) := by
  refine ⟨(total_translate_iff n u c).mpr hc.1, ?_, ?_⟩
  · intro he
    exact hc.2.1 (calc
      c = translate n (-u) (translate n u c) := (translate_cancel n u c).symm
      _ = translate n (-u) 0 := congrArg (translate n (-u)) he
      _ = 0 := rfl)
  · intro S hS
    let T : Set (Digits n) := {t | t - u ∈ S}
    have he : translate n u (mask n c T) = mask n (translate n u c) S := by
      funext t
      simp [T, translate, mask]
    have hzero := (total_translate_iff n u (mask n c T)).mp (he ▸ hS)
    rcases hc.2.2 T hzero with hz | hfull
    · left
      rw [← he, hz]
      rfl
    · right
      rw [← he, hfull]

omit [DecidableEq P] in
private theorem coeff_zero_axis {p : P} {t : Digits n} {b : BasisDigits n}
    (h0 : t p ≠ 0) (hb : t p ≠ (b p).succ) : coeff n t b = 0 := by
  exact prod_eq_zero (mem_univ p) (by simp [digitCoeff, h0, hb])

theorem slice_zero_of_missing_zero
    (hp : ∀ p, (n p + 1).Prime) (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))
    {c : Array n} (hc : PrimeCycle.total n c = 0) {p : P}
    (hmiss : ∀ t : Digits n, t p = 0 → c t = 0) (a : Fin (n p + 1)) :
    PrimeCycle.total n (mask n c {t | t p = a}) = 0 := by
  have hc' := (CyclotomicRank.total_eq_zero_iff n hp hco c).mp hc
  apply (CyclotomicRank.total_eq_zero_iff n hp hco _).mpr
  funext b
  have hz : ∀ t : Digits n, t p ≠ (b p).succ → c t * coeff n t b = 0 := by
    intro t h
    by_cases h0 : t p = 0
    · simp [hmiss t h0]
    · simp [coeff_zero_axis n h0 h]
  by_cases hb : (b p).succ = a
  · have H : canonical n (mask n c {t | t p = a}) b = canonical n c b := by
      unfold canonical
      apply sum_congr rfl
      intro t _
      by_cases hta : t p = a
      · simp [mask, hta]
      · simp [mask, hta, hz t (by simpa [hb] using hta)]
    rw [H, hc']
  · unfold canonical
    apply sum_eq_zero
    intro t _
    by_cases hta : t p = a
    · simpa only [mask, Set.mem_ofPred_eq, hta, ite_true] using
        hz t (fun he => hb (he.symm.trans hta))
    · simp [mask, hta]

/-- In a minimal relation, each axis is either constant on the support
or is surjected onto by the support. -/
theorem constant_or_full
    (hp : ∀ p, (n p + 1).Prime) (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))
    {c : Array n} (hc : Minimal n c) (p : P) :
    (∃ a, ∀ t ∈ support n c, t p = a) ∨
      (∀ a, ∃ t ∈ support n c, t p = a) := by
  by_cases hf : ∀ a, ∃ t ∈ support n c, t p = a
  · exact Or.inr hf
  · left
    push Not at hf
    obtain ⟨a, ha⟩ := hf
    let u : Digits n := Function.update 0 p a
    have hu : u p = a := by simp [u]
    let d := translate n u c
    have hd : Minimal n d := minimal_translate n hc u
    have hm (t : Digits n) (ht : t p = 0) : d t = 0 := by
      by_contra hn
      exact ha (t + u) ((mem_support n).mpr hn) (by simp [Pi.add_apply, ht, hu])
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hd.2.1
    have hx' : d x ≠ 0 := hx
    have hh := slice_zero_of_missing_zero n hp hco hd.1 hm (x p)
    rcases hd.2.2 {t | t p = x p} hh with hzero | heq
    · exact False.elim (hx' (by simpa [mask] using congrFun hzero x))
    · refine ⟨x p + a, fun t ht => ?_⟩
      have ht' := (mem_support n).mp ht
      have ht'' : d (t - u) ≠ 0 := by simpa [d, translate] using ht'
      have htx : (t - u) p = x p := by
        by_contra hne
        have hmem : (t - u) ∉ {v : Digits n | v p = x p} := hne
        have h := congrFun heq (t - u)
        simp only [mask, ite_eq_right hmem] at h
        exact ht'' h.symm
      have hsum : (t - u + u) p = x p + a := by simp [Pi.add_apply, htx, hu]
      simpa using hsum

theorem axis_bound
    (hp : ∀ p, (n p + 1).Prime) (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))
    {c : Array n} (hc : Minimal n c) {p : P} {x y : Digits n}
    (hx : x ∈ support n c) (hy : y ∈ support n c) (hne : x p ≠ y p) :
    n p + 1 ≤ (support n c).card := by
  rcases constant_or_full n hp hco hc p with ⟨a, ha⟩ | hall
  · exact False.elim (hne ((ha x hx).trans (ha y hy).symm))
  · have he : (support n c).image (fun t => t p) = univ := by
      ext a
      simp only [mem_image, mem_univ, iff_true]
      exact hall a
    simpa [he] using (Finset.card_image_le (s := support n c) (f := fun t => t p))

end
end Unity.RelationAxes
