module

public import UnityRelations.RectangleMeasure
public import UnityRelations.PrimePalette
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! The adaptive basis average in each of the two quotients feeds the
actual Rado partition; both reserved rectangles stay in their own
independent class. -/

namespace Unity.RectangleBasis

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

variable {k : ℕ} (a : Fin k → ℕ)
  (C : ∀ i : Fin k, Finset (Fin (a i + 1)))

def rect : Set (Digits a) := {t | ∀ i, t i ∈ C i}

theorem retention_of_first_exit (t : Digits a) (hC : ∀ i, (C i).card < a i + 1)
    (ht : t ∉ rect a C)
    (hhalf : ∀ i : Fin k,
      (1 - 1 / ((a i + 1 - (C i).card : ℕ) : ℝ)) *
        (∏ j ∈ (univ.filter (fun j : Fin k => i < j)), (1 - 1 / ((a j + 1 : ℕ) : ℝ))) ≥ 1/2) :
    Nat.card (Choice a C) ≤ 2 * Nat.card {d : Choice a C // t ∈ retained a (cutOf a C d)} := by
  have hN : (univ.filter (fun i => t i ∉ C i)).Nonempty := by
    change ¬ (∀ i, t i ∈ C i) at ht
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let r := (univ.filter (fun i => t i ∉ C i)).min' hN
  have hr : t r ∉ C r := (mem_filter.mp
    (show r ∈ univ.filter (fun i => t i ∉ C i) from min'_mem _ hN)).2
  have hp (i : Fin k) (hi : i < r) : t i ∈ C i := by
    by_contra h
    have hmin : r ≤ i := min'_le (univ.filter (fun j => t j ∉ C j)) i
      (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (not_le_of_gt hi) hmin
  have he : ∏ i, factor a C t i =
      (1 - 1 / ((a r + 1 - (C r).card : ℕ) : ℝ)) *
        (∏ j ∈ (univ.filter (fun j : Fin k => r < j)), (1 - 1 / ((a j + 1 : ℕ) : ℝ))) := by
    have hprod (i : Fin k) : factor a C t i =
        if i = r then (1 - 1 / ((a r + 1 - (C r).card : ℕ) : ℝ))
        else if r < i then (1 - 1 / ((a i + 1 : ℕ) : ℝ)) else 1 := by
      by_cases hir : i = r
      · subst i
        have hi : inside a C ⟨r,prefixAt a t r⟩ := fun j => hp j.1 j.2
        simp [factor,hi,hr]
      · rw [ite_eq_right hir]
        by_cases hi : r < i
        · have hbad : ¬ inside a C ⟨i,prefixAt a t i⟩ := fun h => hr (h ⟨r,hi⟩)
          simp [factor,hi,hbad]
        · have hj : i < r := lt_of_le_of_ne (le_of_not_gt hi) hir
          have hgood : inside a C ⟨i,prefixAt a t i⟩ := fun j => hp j.1 (j.2.trans hj)
          simp [factor,hi,hgood,hp i hj]
    simp_rw [hprod]
    rw [← mul_prod_erase univ (fun i => if i = r then _ else if r < i then _ else 1) (mem_univ r)]
    simp only [ite_true]
    apply congrArg (fun v : ℝ => (1 - 1 / ((a r + 1 - (C r).card : ℕ) : ℝ)) * v)
    rw [prod_filter, ← mul_prod_erase univ
      (fun j : Fin k => if r < j then (1 - 1 / ((a j + 1 : ℕ) : ℝ)) else 1) (mem_univ r)]
    simp only [lt_irrefl,ite_false,one_mul]
    exact prod_congr rfl fun j hj => ite_eq_right ((mem_erase.mp hj).1)
  have h := retention_ratio a C t hC
  rw [he] at h
  have hpositive : (0 : ℝ) < Nat.card (Choice a C) := by
    rw [card_choices,Nat.cast_prod]
    apply prod_pos
    intro u _
    have hi := hC u.1
    unfold menu
    split
    · rw [card_compl,Fintype.card_fin]
      exact_mod_cast Nat.sub_pos_of_lt hi
    · simp; positivity
  have hh := (le_div_iff₀ hpositive).mp ((hhalf r).trans_eq h.symm)
  have hr' : (Nat.card (Choice a C) : ℝ) ≤
      2 * Nat.card {d : Choice a C // t ∈ retained a (cutOf a C d)} := by linarith
  exact_mod_cast hr'

variable (F : Fin 2 → ∀ i : Fin k, Finset (Fin (a i + 1)))

set_option maxHeartbeats 850000 in
/-- A half-retention family in each colour class produces a rationally
independent partition containing both prescribed rectangles. -/
theorem partition_reserve
    (hp : ∀ p, (a p + 1).Prime) (hco : ∀ p q, p ≠ q → (a p + 1).Coprime (a q + 1))
    (hdis : Disjoint (rect a (F 0)) (rect a (F 1)))
    (hne : ∀ i : Fin 2, Nat.card (Choice a (F i)) > 0)
    (hhalf : ∀ (i : Fin 2) (t : Digits a), t ∉ rect a (F i) →
      Nat.card (Choice a (F i)) ≤ 2 * Nat.card {d : Choice a (F i) //
        t ∈ retained a (cutOf a (F i) d)}) :
    ∃ χ : Digits a → Fin 2,
      (∀ i, ∀ t ∈ rect a (F i), χ t = i) ∧
      ∀ i, LinearIndepOn ℚ (PrimeCycle.value a) {t | χ t = i} := by
  classical
  let R := fun i : Fin 2 => rect a (F i)
  let N := {t : Digits a // t ∉ R 0 ∧ t ∉ R 1}
  let U := fun i : Fin 2 => Submodule.span ℚ (PrimeCycle.value a '' R i)
  let v := fun (i : Fin 2) (t : N) => (U i).mkQ (PrimeCycle.value a t.1)
  let _ : Fintype N := Fintype.ofFinite _
  have hon (i : Fin 2) (t : N) : t.1 ∉ R i := by
    fin_cases i
    · exact t.2.1
    · exact t.2.2
  have hind (i : Fin 2) : LinearIndepOn ℚ (PrimeCycle.value a) (R i) := by
    have _ : Nonempty (Choice a (F i)) := Nat.card_pos_iff.mp (hne i) |>.1
    let d : Choice a (F i) := Classical.choice inferInstance
    exact (independent a hp hco (cutOf a (F i) d)).mono (fun t ht =>
      rect_retained a (F i) d ht)
  have hrank (i : Fin 2) (J : Finset N) : J.card ≤ 2 * Module.finrank ℚ (Submodule.span ℚ
      (v i '' (J : Set N))) := by
    let D := Choice a (F i)
    have _ : Finite D := (Nat.card_pos_iff.mp (hne i)).2
    let _ : Fintype D := Fintype.ofFinite _
    let B (d : D) : Finset N := univ.filter (fun t => t.1 ∈ retained a (cutOf a (F i) d))
    have hB (d : D) : LinearIndependent ℚ (fun j : (B d : Set N) => v i j.1) := by
      let T : Set (Digits a) := {x | (x ∉ R 0 ∧ x ∉ R 1) ∧ x ∈ retained a (cutOf a (F i) d)}
      have hT : Disjoint (R i) T := Set.disjoint_left.mpr (fun x hx ht => hon i ⟨x,ht.1⟩ hx)
      have hh : LinearIndepOn ℚ ((U i).mkQ ∘ PrimeCycle.value a) T :=
        ((hind i).quotient_iff_union hT).mpr ((independent a hp hco (cutOf a (F i) d)).mono
          (Set.union_subset (fun x hx => rect_retained a (F i) d hx) (fun _ hx => hx.2)))
      let e (t : (B d : Set N)) : T := ⟨t.1.1,t.1.2,(mem_filter.mp t.2).2⟩
      have he : Function.Injective e := fun x y h => Subtype.ext
        (Subtype.ext (congrArg (fun j : T => j.1) h))
      change LinearIndependent ℚ (fun j : T => (U i).mkQ (PrimeCycle.value a j.1)) at hh
      exact hh.comp e he
    let L := (Fintype.card D + 1) / 2
    have hcard : Fintype.card D = Nat.card (Choice a (F i)) := Nat.card_eq_fintype_card.symm
    have hpos : 0 < L := by have := hne i; dsimp [L]; omega
    have hcover (t : N) : L ≤ (univ.filter fun d => t ∈ B d).card := by
      have hh := hhalf i t.1 (hon i t)
      have he : (univ.filter fun d => t ∈ B d).card =
          Nat.card {d : Choice a (F i) // t.1 ∈ retained a (cutOf a (F i) d)} := by
        let _ := Fintype.ofFinite {d : Choice a (F i) // t.1 ∈ retained a (cutOf a (F i) d)}
        rw [Nat.card_eq_fintype_card]
        refine (Fintype.card_of_finset' (p := {d : D | t.1 ∈ retained a (cutOf a (F i) d)})
            (univ.filter (fun d : D => t ∈ B d)) ?_).symm
        intro d
        simp [B]
      dsimp [L]
      omega
    have h := RootRado.incidence_rank (K := ℚ) (v i) B hB L hcover J
    apply Nat.le_of_mul_le_mul_right (c := L) _ hpos
    exact h.trans (by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (by dsimp [L]; omega))
  obtain ⟨χ,hχ⟩ := RootRado.colored_rado (K := ℚ) v (fun J => by
    have h0 := hrank 0 J
    have h1 := hrank 1 J
    rw [Fin.sum_univ_two]
    omega)
  let χ' (t : Digits a) : Fin 2 := if h0 : t ∈ R 0 then 0 else if h1 : t ∈ R 1 then 1 else χ ⟨t,h0,h1⟩
  have hR (i : Fin 2) (t : Digits a) (ht : t ∈ R i) : χ' t = i := by
    fin_cases i
    · change t ∈ R 0 at ht
      change χ' t = 0
      simp [χ',ht]
    · change t ∈ R 1 at ht
      change χ' t = 1
      have h0 : t ∉ R 0 := fun hh => Set.disjoint_left.mp hdis hh ht
      simp [χ',h0,ht]
  have hlookup (t : N) : χ' t.1 = χ t := by simp [χ',t.2.1,t.2.2]
  refine ⟨χ',hR,?_⟩
  intro i
  let T : Set (Digits a) := {t | ∃ h : t ∉ R 0 ∧ t ∉ R 1, χ ⟨t,h⟩ = i}
  have hh : LinearIndepOn ℚ ((U i).mkQ ∘ PrimeCycle.value a) T := by
    let e (t : T) : {t : N // χ t = i} := ⟨⟨t.1,t.2.choose⟩,t.2.choose_spec⟩
    have he : Function.Injective e := fun x y h => Subtype.ext
      (congrArg (fun z : {t : N // χ t = i} => z.1.1) h)
    exact (hχ i).comp e he
  apply ((hind i).union_of_quotient hh).mono
  intro t ht
  by_cases h0 : t ∈ R 0
  · have hi : (0 : Fin 2) = i := (hR 0 t h0).symm.trans ht
    exact Or.inl (hi ▸ h0)
  · by_cases h1 : t ∈ R 1
    · have hi : (1 : Fin 2) = i := (hR 1 t h1).symm.trans ht
      exact Or.inl (hi ▸ h1)
    · exact Or.inr ⟨⟨h0,h1⟩,(hlookup ⟨t,h0,h1⟩).symm.trans ht⟩

end
end Unity.RectangleBasis
