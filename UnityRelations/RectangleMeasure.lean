module

public import UnityRelations.RectangleBasis
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Exact probability for an adaptive tensor basis to retain a prescribed
root. We count menus and their Cartesian products, so no external
probability model or measure normalization is involved. -/

namespace Unity.RectangleBasis

open Finset CyclotomicBox
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} (a : Fin k → ℕ)
  (C : ∀ i : Fin k, Finset (Fin (a i + 1)))

local instance (i : Fin k) : Fintype (Prefix a i) := by unfold Prefix; infer_instance

abbrev Node := Σ i : Fin k, Prefix a i

def inside (u : Node a) : Prop := ∀ j : {j : Fin k // j < u.1}, u.2 j ∈ C j.1

def menu (u : Node a) : Finset (Fin (a u.1 + 1)) :=
  if inside a C u then (C u.1)ᶜ else univ

def Choice := ∀ u : Node a, ↥(menu a C u)

def cutOf (d : Choice a C) (i : Fin k) (v : Prefix a i) : Fin (a i + 1) := (d ⟨i,v⟩).1

theorem rect_retained (d : Choice a C) {t : Digits a} (ht : ∀ i, t i ∈ C i) :
    t ∈ retained a (cutOf a C d) := by
  intro i e
  have hi : inside a C ⟨i,prefixAt a t i⟩ := fun j => ht j.1
  have hd := (d ⟨i,prefixAt a t i⟩).2
  have hm := mem_compl.mp (show cutOf a C d i (prefixAt a t i) ∈ (C i)ᶜ by
    simpa only [menu, ite_eq_left hi, cutOf] using hd)
  exact hm (e ▸ ht i)

def restrictedMenu (t : Digits a) (u : Node a) : Finset (Fin (a u.1 + 1)) :=
  if u.2 = prefixAt a t u.1 then (menu a C u).erase (t u.1) else menu a C u

theorem restricted_subset (t : Digits a) (u : Node a) :
    restrictedMenu a C t u ⊆ menu a C u := by
  unfold restrictedMenu
  split
  · exact erase_subset _ _
  · exact Subset.refl _

def surviveEquiv (t : Digits a) :
    {d : Choice a C // t ∈ retained a (cutOf a C d)} ≃
      (∀ u : Node a, ↥(restrictedMenu a C t u)) where
  toFun d u := ⟨(d.1 u).1, by
    by_cases h : u.2 = prefixAt a t u.1
    · rw [restrictedMenu, ite_eq_left h]
      refine mem_erase.mpr ⟨?_,(d.1 u).2⟩
      obtain ⟨i,v⟩ := u
      simp only at h
      subst v
      exact (d.2 i).symm
    · simpa only [restrictedMenu, ite_eq_right h] using (d.1 u).2⟩
  invFun d := ⟨fun u => ⟨(d u).1, restricted_subset a C t u (d u).2⟩, by
    intro i
    let u : Node a := ⟨i,prefixAt a t i⟩
    have h : (d u).1 ∈ restrictedMenu a C t u := (d u).2
    have h' : (d u).1 ∈ (menu a C u).erase (t i) := by simpa [restrictedMenu,u] using h
    exact (mem_erase.mp h').1.symm⟩
  left_inv d := Subtype.ext (funext (fun u => Subtype.ext rfl))
  right_inv d := funext (fun u => Subtype.ext rfl)

theorem card_choices :
    Nat.card (Choice a C) = ∏ u : Node a, (menu a C u).card := by
  let _ (u : Node a) : Fintype ↥(menu a C u) := inferInstance
  let _ : Fintype (Choice a C) := by unfold Choice; infer_instance
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pi.trans (prod_congr rfl (fun _ _ => Fintype.card_coe _))

theorem card_retained (t : Digits a) :
    Nat.card {d : Choice a C // t ∈ retained a (cutOf a C d)} =
      ∏ u : Node a, (restrictedMenu a C t u).card := by
  let _ (u : Node a) : Fintype ↥(restrictedMenu a C t u) := inferInstance
  rw [Nat.card_congr (surviveEquiv a C t), Nat.card_eq_fintype_card, Fintype.card_pi]
  exact prod_congr rfl fun _ _ => Fintype.card_coe _

def factor (t : Digits a) (i : Fin k) : ℝ :=
  if inside a C ⟨i,prefixAt a t i⟩ then
    if t i ∈ C i then 1 else 1 - 1 / ((a i + 1 - (C i).card : ℕ) : ℝ)
  else 1 - 1 / (a i + 1 : ℕ)

theorem retention_ratio (t : Digits a) (hC : ∀ i, (C i).card < a i + 1) :
    (Nat.card {d : Choice a C // t ∈ retained a (cutOf a C d)} : ℝ) /
      Nat.card (Choice a C) = ∏ i, factor a C t i := by
  have hM (u : Node a) : 0 < (menu a C u).card := by
    unfold menu
    split
    · rw [card_compl, Fintype.card_fin]
      exact Nat.sub_pos_of_lt (hC u.1)
    · simp
  rw [card_retained,card_choices,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,Fintype.prod_sigma]
  apply prod_congr rfl
  intro i _
  have hrest (v : Prefix a i) : ((restrictedMenu a C t ⟨i,v⟩).card : ℝ) /
      (menu a C ⟨i,v⟩).card = if v = prefixAt a t i then factor a C t i else 1 := by
    by_cases hv : v = prefixAt a t i
    · subst v
      simp only [restrictedMenu, ite_true]
      unfold factor
      by_cases hi : inside a C ⟨i,prefixAt a t i⟩
      · by_cases hm : t i ∈ C i
        · change (((menu a C ⟨i,prefixAt a t i⟩).erase (t i)).card : ℝ) / _ = _
          have hn : t i ∉ menu a C ⟨i,prefixAt a t i⟩ := by simp [menu,hi,hm]
          rw [erase_eq_of_notMem hn,div_self (by exact_mod_cast (hM ⟨i,prefixAt a t i⟩).ne')]
          simp only [ite_eq_left hi,ite_eq_left hm]
        · have hmem : t i ∈ menu a C ⟨i,prefixAt a t i⟩ := by simp [menu,hi,hm]
          have he : (menu a C ⟨i,prefixAt a t i⟩).card = a i + 1 - (C i).card := by
            rw [menu,ite_eq_left hi,card_compl,Fintype.card_fin]
          have hpos := hM ⟨i,prefixAt a t i⟩
          rw [card_erase_of_mem hmem, Nat.cast_sub (by omega), he]
          simp only [ite_eq_right hm,ite_eq_left hi, Nat.cast_one]
          rw [sub_div,div_self (by exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt (hC i))))]
      · have hmem : t i ∈ menu a C ⟨i,prefixAt a t i⟩ := by simp [menu,hi]
        have he : (menu a C ⟨i,prefixAt a t i⟩).card = a i + 1 := by simp [menu,hi]
        have hpos := hM ⟨i,prefixAt a t i⟩
        rw [card_erase_of_mem hmem, Nat.cast_sub (by omega), he]
        simp only [ite_eq_right hi, Nat.cast_one]
        rw [sub_div,div_self (by positivity : ((a i + 1 : ℕ) : ℝ) ≠ 0)]
    · simp [restrictedMenu, hv, Nat.ne_of_gt (hM ⟨i,v⟩)]
  simp_rw [hrest]
  simp

end
end Unity.RectangleBasis
