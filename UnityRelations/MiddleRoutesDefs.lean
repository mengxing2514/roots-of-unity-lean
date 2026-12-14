module

public import UnityRelations.MiddleAxis
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

variable {τ : Type} [Fintype τ] {p m d : ℕ} {u : Fin p → ℂ} {E : τ → Multiset ℂ}

/-- The slots include spaces left empty by retired letters. -/
def mass (E : τ → Multiset ℂ) : ℕ := ∑ t, (E t).card

def N (m : ℕ) (E : τ → Multiset ℂ) (u : Fin p → ℂ) (i : Fin p) : ℕ :=
  ∑ t, ((E t).filter (fun x => proj p m x = u i)).card

def projected (m d : ℕ) (L : Row) : Multiset ℂ :=
  L.map fun z => proj m d z.1

def bucket (m : ℕ) (u : Fin p → ℂ) (M : Multiset ℂ) (i : Fin p) : Multiset ℂ :=
  (M.filter fun z => proj p m z = u i).map (proj m p)

theorem exists_sorted (hp : p.Prime) (m : ℕ) (E : τ → Multiset ℂ) :
    ∃ u : Fin p → ℂ, (∀ i, u i ^ p = 1) ∧ Function.Injective u ∧ Monotone (N m E u) := by
  let w := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  let v (i : Fin p) := w ^ i.val
  let e := Tuple.sort (N m E v)
  refine ⟨v ∘ e, ?_, ?_, Tuple.monotone_sort (N m E v)⟩
  · intro i
    simp only [Function.comp_apply, v, pow_right_comm w (e i).val, hw.pow_eq_one, one_pow]
  · intro i j h
    exact e.injective (Fin.ext (hw.pow_inj (e i).isLt (e j).isLt h))

theorem bucket_N (m : ℕ) (E : τ → Multiset ℂ) (u : Fin p → ℂ) (i : Fin p) :
    ∑ t, (bucket m u (E t) i).card = N m E u i := by
  simp only [bucket, N, Multiset.card_map]

theorem bucket_pow (hc : p.Coprime m) {M : Multiset ℂ} (hM : ∀ x ∈ M, x ^ (p*m) = 1)
    (u : Fin p → ℂ) (i : Fin p) : ∀ y ∈ bucket m u M i, y ^ m = 1 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  exact proj_pow_right hc (hM x (Multiset.mem_filter.mp hx).1)

theorem bucket_card (hp : p.Prime) (hc : p.Coprime m)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) {M : Multiset ℂ}
    (hM : ∀ x ∈ M, x ^ (p*m) = 1) : (∑ i, (bucket m u M i).card) = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [bucket]
  | cons x M ih =>
    obtain ⟨j,hj⟩ := exists_digit hp hu hi (proj_pow hc (hM x (Multiset.mem_cons_self ..)))
    have h (i : Fin p) : (bucket m u (x ::ₘ M) i).card =
        (if j = i then 1 else 0) + (bucket m u M i).card := by
      by_cases hji : j = i <;> simp [bucket,hj,hi.eq_iff,hji,add_comm]
    simp only [h, sum_add_distrib, Multiset.card_cons]
    rw [ih (fun y hy => hM y (Multiset.mem_cons_of_mem hy)),add_comm]
    simp

theorem sum_N (hp : p.Prime) (hc : p.Coprime m)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u)
    (hE : ∀ t, ∀ x ∈ E t, x ^ (p*m) = 1) :
    (∑ i, N m E u i) = mass E := by
  simp_rw [← bucket_N]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => bucket_card hp hc hu hi (hE t)

end Unity.MiddleRoutes
end
