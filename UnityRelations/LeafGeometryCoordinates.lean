module

public import UnityRelations.LeafGeometryAxes
import Mathlib.Tactic.Ring

/-! # Extending the occupied high rows by zero -/

@[expose] public section
noncomputable section
namespace Unity.LeafGeometry
open Finset CyclotomicSlice
open scoped Classical

variable {ι : Type} {n d : ℕ}

abbrev Array (n d : ℕ) := Coord n → Coord d → ℤ

def expand (hd : Squarefree d) (e : ι ↪ Coord n) (a : ι → R d → ℤ) : Array n d :=
  Function.extend e (fun i x => a i (rootsEquiv hd x)) 0

theorem expand_apply (hd : Squarefree d) (e : ι ↪ Coord n) (a : ι → R d → ℤ)
    (i : ι) (x : Coord d) : expand hd e a (e i) x = a i (rootsEquiv hd x) :=
  congrFun (e.injective.extend_apply (fun i x => a i (rootsEquiv hd x)) 0 i) x

theorem expand_off (hd : Squarefree d) (e : ι ↪ Coord n) (a : ι → R d → ℤ)
    (y : Coord n) (hy : y ∉ Set.range e) : expand hd e a y = 0 :=
  Function.extend_apply' _ _ y hy

variable [Fintype ι]

theorem sum_rows {M : Type*} [AddCommMonoid M] (e : ι ↪ Coord n)
    (f : Coord n → M) (hf : ∀ y, y ∉ Set.range e → f y = 0) :
    ∑ y, f y = ∑ i, f (e i) := by
  rw [← sum_image e.injective.injOn]
  exact (sum_subset (subset_univ _) (fun y _ hy => hf y (by
    rintro ⟨i,rfl⟩
    exact hy (mem_image_of_mem _ (mem_univ i))))).symm

theorem expand_energy [Fintype (R d)] (hd : Squarefree d) (e : ι ↪ Coord n)
    (a : ι → R d → ℤ) :
    (∑ y, ∑ x, (expand hd e a y x : ℝ)^2) = ∑ i, ∑ x, (a i x : ℝ)^2 := by
  rw [sum_rows e _ (fun y hy => by simp [expand_off hd e a y hy])]
  apply sum_congr rfl
  intro i _
  simp only [expand_apply]
  exact (rootsEquiv hd).sum_comp (fun x => (a i x : ℝ)^2)

def weighted (c : Array n d) : ℂ :=
  ∑ x, ∑ y, (c y x : ℂ) * (PrimeCycle.value (axes d) x * PrimeCycle.value (axes n) y)

theorem weighted_sub (c b : Array n d) : weighted (c-b) = weighted c - weighted b := by
  simp only [weighted,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

omit [Fintype ι] in
theorem expand_row [Fintype (R d)] (hd : Squarefree d) (e : ι ↪ Coord n)
    (a : ι → R d → ℤ) (i : ι) :
    PrimeCycle.total (axes d) (expand hd e a (e i)) = ∑ x, (a i x : ℂ) * (x : ℂ) := by
  simp only [PrimeCycle.total,expand_apply]
  exact (rootsEquiv hd).sum_comp (fun x => (a i x : ℂ) * (x : ℂ))

theorem expand_weighted [Fintype (R d)] (hd : Squarefree d) (e : ι ↪ Coord n)
    (g v : ι → ℂ) (he : ∀ i, PrimeCycle.value (axes n) (e i) = g i)
    (a : ι → R d → ℤ) (hv : ∀ i, v i = ∑ x, (a i x : ℂ) * (x : ℂ)) :
    weighted (expand hd e a) = ∑ i, g i * v i := by
  rw [weighted,sum_comm,sum_rows e _ (fun y hy => by simp [expand_off hd e a y hy])]
  apply sum_congr rfl
  intro i _
  rw [hv i,← expand_row hd e a i,PrimeCycle.total,mul_sum,he i]
  apply sum_congr rfl
  intro x _
  ring

end Unity.LeafGeometry
end
