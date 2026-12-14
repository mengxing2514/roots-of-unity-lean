module

public import UnityRelations.RelationAxes
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! A cyclic tensor basis may delete a different digit under every
prefixAt. Rather than a field-tower argument, pick a minimal subrelation:
once its previous digits are constant, the current digit omits the
common deletion, so it too must be constant. -/

namespace Unity.RectangleBasis

open Finset CyclotomicBox RelationAxes
open scoped BigOperators Classical
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

theorem total_mask (c : Array n) (S : Finset (Digits n)) :
    PrimeCycle.total n (mask n c S) =
      ∑ t ∈ S, (c t : ℂ) * PrimeCycle.value n t := by
  simp only [PrimeCycle.total, mask, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, ← sum_filter]
  have h : (univ.filter (fun t => t ∈ (S : Set (Digits n)))) = S := by ext t; simp
  rw [h]

theorem support_mask (c : Array n) (S : Finset (Digits n)) (hS : S ⊆ support n c) :
    support n (mask n c S) = S := by
  ext t
  rw [mem_support]
  by_cases h : t ∈ S
  · have h' : t ∈ (S : Set (Digits n)) := h
    simp [mask,h,h',(mem_support n).mp (hS h)]
  · simp [mask,h]

/-- Minimality here means absence of a zero *subsum*, not minimality
among all vectors supported on the same set. -/
theorem minimal_mask_of_total (c : Array n) (hc : PrimeCycle.total n c = 0) (hne : c ≠ 0) :
    ∃ S ⊆ support n c, Minimal n (mask n c S) := by
  classical
  let u := support n c
  have hu : u.Nonempty := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
    exact ⟨t,(mem_support n).mpr ht⟩
  have hmu : mask n c u = c := by
    funext t
    by_cases ht : c t = 0 <;> simp [mask,u,support,ht]
  let F := u.powerset.filter (fun S : Finset (Digits n) => S.Nonempty ∧ PrimeCycle.total n (mask n c S) = 0)
  have hF : F.Nonempty := ⟨u, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hu, by rw [hmu]; exact hc⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image F card hF
  obtain ⟨hs,hneS,hz⟩ := mem_filter.mp hS
  have hS' := mem_powerset.mp hs
  have hSup := support_mask n c S hS'
  refine ⟨S,hS',hz,?_,?_⟩
  · obtain ⟨t,ht⟩ := hneS
    intro h
    have h' := (mem_support n).mp (hSup.symm ▸ ht)
    exact h' (congrFun h t)
  · intro T hT
    let U := S.filter (· ∈ T)
    have hU : mask n (mask n c S) T = mask n c U := by
      funext t
      by_cases hts : t ∈ S <;> by_cases htT : t ∈ T <;> simp [mask,U,hts,htT]
    by_cases hu' : U.Nonempty
    · have hUS : U ⊆ S := filter_subset _ _
      have huu : U ∈ F := mem_filter.mpr
        ⟨mem_powerset.mpr (hUS.trans hS'), hu', by simpa only [hU] using hT⟩
      have hEq : U = S := eq_of_subset_of_card_le hUS (hmin _ huu)
      right
      rw [hU,hEq]
    · left
      rw [hU,not_nonempty_iff_eq_empty.mp hu']
      funext t
      simp [mask]

theorem total_ne_zero_of_single_support {c : Array n} {x : Digits n}
    (hx : x ∈ support n c) (hs : ∀ t ∈ support n c, t = x) :
    PrimeCycle.total n c ≠ 0 := by
  have h : ∑ t, (c t : ℂ) * PrimeCycle.value n t = (c x : ℂ) * PrimeCycle.value n x := by
    apply sum_eq_single x
    · intro t _ hne
      have hc : c t = 0 := by by_contra h; exact hne (hs t ((mem_support n).mpr h))
      simp [hc]
    · simp
  have hx' : (c x : ℂ) ≠ 0 := by exact_mod_cast (mem_support n).mp hx
  unfold PrimeCycle.total
  rw [h]
  exact mul_ne_zero hx' (PrimeCycle.root n x).property.ne_zero

section Ordered

variable {k : ℕ} (a : Fin k → ℕ)

def Prefix (i : Fin k) := ∀ j : {j : Fin k // j < i}, Fin (a j.1 + 1)

def prefixAt (t : Digits a) (i : Fin k) : Prefix a i := fun j => t j.1

def retained (cut : ∀ i, Prefix a i → Fin (a i + 1)) : Set (Digits a) :=
  {t | ∀ i, t i ≠ cut i (prefixAt a t i)}

/-- Integer independence of an adaptively shortened basis. -/
theorem integral_independent
    (hp : ∀ p, (a p + 1).Prime) (hco : ∀ p q, p ≠ q → (a p + 1).Coprime (a q + 1))
    (cut : ∀ i, Prefix a i → Fin (a i + 1)) (c : Array a)
    (hc : ∀ t ∈ support a c, t ∈ retained a cut) (hzero : PrimeCycle.total a c = 0) :
    c = 0 := by
  by_contra hne
  obtain ⟨S,hS,hm⟩ := minimal_mask_of_total a c hzero hne
  let d := mask a c S
  have hds : support a d ⊆ support a c := by simpa [d,support_mask a c S hS] using hS
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hm.2.1
  have hxs : x ∈ support a d := (mem_support a).mpr hx
  have hconstant (j : ℕ) : ∀ i : Fin k, i.val < j → ∀ t ∈ support a d, t i = x i := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro i hi t ht
      by_cases hil : i.val < j
      · exact ih i hil t ht
      · have hi' : i.val = j := by omega
        have hpr (y : Digits a) (hy : y ∈ support a d) : prefixAt a y i = prefixAt a x i := by
          funext l
          exact ih l.1 (by simpa [← hi'] using l.2) y hy
        have hmiss (y : Digits a) (hy : y ∈ support a d) : y i ≠ cut i (prefixAt a x i) := by
          rw [← hpr y hy]
          exact hc y (hds hy) i
        rcases constant_or_full a hp hco hm i with ⟨b,hb⟩ | hfull
        · exact (hb t ht).trans (hb x hxs).symm
        · obtain ⟨y,hy,hye⟩ := hfull (cut i (prefixAt a x i))
          exact False.elim (hmiss y hy hye)
  have hs (t : Digits a) (ht : t ∈ support a d) : t = x := funext (fun i => hconstant k i i.isLt t ht)
  exact total_ne_zero_of_single_support a hxs hs hm.1

/-- Rational independence follows by clearing a single common denominator. -/
theorem independent
    (hp : ∀ p, (a p + 1).Prime) (hco : ∀ p q, p ≠ q → (a p + 1).Coprime (a q + 1))
    (cut : ∀ i, Prefix a i → Fin (a i + 1)) :
    LinearIndepOn ℚ (PrimeCycle.value a) (retained a cut) := by
  classical
  let S := retained a cut
  let _ := Fintype.ofFinite S
  apply Fintype.linearIndependent_iff.mpr
  intro f hf t
  obtain ⟨⟨w,hw⟩,hh⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) f
  choose z hz using hh
  have hzr (t : S) : (z t : ℚ) = (w : ℚ) * f t := by simpa using hz t
  let c : Digits a → ℤ := fun x => if h : x ∈ S then z ⟨x,h⟩ else 0
  have hcs (x : Digits a) (hx : x ∈ support a c) : x ∈ S := by
    by_contra hn
    exact ((mem_support a).mp hx) (by simp [c,hn])
  have hct : PrimeCycle.total a c = 0 := by
    unfold PrimeCycle.total
    rw [← sum_filter_of_ne (p := (· ∈ S)) (fun x _ h => by
      by_contra h'
      exact h (by simp [c,h']))]
    rw [sum_subtype (p := (· ∈ S)) _ (by simp) (fun x => (c x : ℂ) * PrimeCycle.value a x)]
    have hsv : ((w : ℤ) : ℂ) * (∑ t : S, f t • PrimeCycle.value a t) = 0 := by rw [hf,mul_zero]
    rw [mul_sum] at hsv
    convert hsv using 1
    apply sum_congr rfl
    intro s _
    rw [show c s = z s from dite_eq_left s.2, show (z s : ℂ) = (w : ℂ) * (f s : ℂ) by exact_mod_cast hzr s]
    simp [Algebra.smul_def, mul_assoc]
  have hce := integral_independent a hp hco cut c hcs hct
  have he : z t = 0 := by simpa [c,t.2] using congrFun hce t.1
  have hzt := hzr t
  rw [he,Int.cast_zero] at hzt
  have hW : (w : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hw
  exact (mul_eq_zero.mp hzt.symm).resolve_left hW

end Ordered
end
end Unity.RectangleBasis
