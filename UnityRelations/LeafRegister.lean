module

public import UnityRelations.LeafBookDefs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose

/-! # Registering all coefficients of fixed row multisets

One label represents one occurrence of a root. When the same root occurs
several times, any ordering of its integer coefficients works.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafRegister
open Unity.MiddleScan Unity.LeafBook Finset
open scoped Classical

variable {α ι J : Type} [Fintype ι] {s : Finset α} {H : ℕ}

/-- A box of integral coefficient arrays can be coded with 2H+1 symbols. -/
theorem image_card [Fintype J] [DecidableEq (J → ℤ)] (c : α → J → ℤ)
    (h : ∀ w ∈ s, ∀ j, (c w j).natAbs ≤ H) :
    (s.image c).card ≤ (2*H+1)^Fintype.card J := by
  have hb (y : ↥(s.image c)) (j : J) : (y.val j).natAbs ≤ H := by
    obtain ⟨w, hw, he⟩ := mem_image.mp y.property
    rw [← he]
    exact h w hw j
  let encode (y : ↥(s.image c)) (j : J) : Fin (2*H+1) :=
    ⟨(y.val j + H).toNat, by have := hb y j; omega⟩
  have hi : Function.Injective encode := by
    intro u v he
    apply Subtype.ext
    funext j
    have he' : (u.val j + H).toNat = (v.val j + H).toNat :=
      congrArg Fin.val (congrFun he j)
    have := hb u j
    have := hb v j
    omega
  have hc := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc
  exact hc

private def row {n : ℕ} (x : Fin n → ℂ) (c : Fin n → ℤ) : Row :=
  univ.val.map fun j => (x j, c j)

private theorem row_cons {n : ℕ} (x : Fin n → ℂ) (c : Fin n → ℤ) (z : ℂ) (a : ℤ) :
    row (Fin.cons z x) (Fin.cons a c) = (z,a) ::ₘ row x c := by
  simp [row, Fin.univ_val_map, List.ofFn_succ]

private theorem row_value {n : ℕ} (x : Fin n → ℂ) (c : Fin n → ℤ) :
    value (row x c) = ∑ j, (c j : ℂ) * x j := by
  rw [value, row, Multiset.map_map]
  rfl

private theorem enumerate (M : Multiset ℂ) :
    ∃ (n : ℕ) (x : Fin n → ℂ), n = M.card ∧
      ∀ L : Row, L.map Prod.fst = M → ∃ c : Fin n → ℤ, row x c = L := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, by simp, ?_⟩
    intro L hL
    have hz : L = 0 := Multiset.map_eq_zero.mp hL
    exact ⟨Fin.elim0, by simp [hz, row]⟩
  | cons z M ih =>
    obtain ⟨n, x, hn, he⟩ := ih
    refine ⟨n+1, Fin.cons z x, by simp [hn], ?_⟩
    intro L hL
    have hz : z ∈ L.map Prod.fst := by rw [hL]; simp
    obtain ⟨⟨v,a⟩, hv, hvz⟩ := Multiset.mem_map.mp hz
    change v = z at hvz
    subst v
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.map_cons] at hL
    have hr : R.map Prod.fst = M := (Multiset.cons_inj_right z).mp hL
    obtain ⟨c, hc⟩ := he R hr
    exact ⟨Fin.cons a c, by rw [row_cons, hc]⟩

/-- Assign labels common to all samples, including the coefficients of repeated
roots. A book knowing the new labels knows every registered row. -/
theorem register (L : α → ι → Row) (M : ι → Multiset ℂ) (g : ι → ℂ)
    (hm : ∀ w ∈ s, ∀ i, (L w i).map Prod.fst = M i)
    (hb : ∀ w ∈ s, ∀ i, ∀ z ∈ L w i, z.2.natAbs ≤ H) :
    ∃ (J : Type) (_ : Fintype J) (Q : J → ℂ) (c : α → J → ℤ),
      Fintype.card J = ∑ i, (M i).card ∧
      (∀ w ∈ s, ∀ j, (c w j).natAbs ≤ H) ∧
      (∀ w ∈ s, (∑ j, (c w j : ℂ) * Q j) = ∑ i, g i * value (L w i)) ∧
      (∀ T ⊆ s, ∀ V : Book α, (∀ j, Known T V (fun w => (c w j : ℂ))) →
        ∀ i, KnownRow T V (fun w => L w i)) := by
  choose n x hn hx using fun i => enumerate (M i)
  have he (w : α) (i : ι) :
      ∃ c : Fin (n i) → ℤ, w ∈ s → row (x i) c = L w i := by
    by_cases hw : w ∈ s
    · obtain ⟨c, hc⟩ := hx i _ (hm w hw i)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose c hc using he
  refine ⟨Σ i, Fin (n i), inferInstance, fun j => g j.1 * x j.1 j.2,
    fun w j => c w j.1 j.2, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_sigma, hn]
  · rintro w hw ⟨i,j⟩
    refine hb w hw i (x i j, c w i j) ?_
    rw [← hc w i hw]
    exact Multiset.mem_map.mpr ⟨j, mem_val.mpr (mem_univ _), rfl⟩
  · intro w hw
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [← hc w i hw, row_value, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp
    ring
  · intro T hT V hknown i
    let f (j : Fin (n i)) : Entry α := (x i j, fun w => c w i j)
    refine ⟨univ.val.map f, ?_, ?_⟩
    · intro z hz
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
      exact hknown ⟨i,j⟩
    · intro w hw
      rw [Multiset.map_map]
      exact hc w i (hT hw)

end Unity.LeafRegister
end
