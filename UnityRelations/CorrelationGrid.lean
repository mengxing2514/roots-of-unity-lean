module

public import UnityRelations.CorrelationMass

/-!
# A square identity for two independent signed geometric samples

At one label write the counts in the samples as (a,b) and (c,d).
Remove k = min(a,b) cancelling pairs from the first sample. For fixed
k and remaining degree n, the two new signed counts are independently
of the form 2i - n, 2j - n. Every pair of choices has the same weight.
This gives a discrete proof of the positivity needed in Section 3.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

/-- A row in the product of the local squares. The coordinates of s
record the cancelled pairs and the remaining degree. -/
abbrev Row {ι : Type*} (s : ι → ℕ × ℕ) := ∀ i, Fin ((s i).2 + 1)

abbrev Grid (ι : Type*) := Σ s : ι → ℕ × ℕ, Row s × Row s

def tile {n : ℕ} (k : ℕ) (i j : Fin (n+1)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let a := i.val + j.val - n
  let b := n - (i.val + j.val)
  ((k+a, k+b), (i.val-a, j.val-a))

def shapeOf {ι : Type*} (z : Config ι × Config ι) (l : ι) : ℕ × ℕ :=
  let k := min (z.1 l).1 (z.1 l).2
  (k, (z.1 l).1 + (z.1 l).2 + ((z.2 l).1 + (z.2 l).2) - 2*k)

/-- Reading a pair of rows as two samples. -/
def samples {ι : Type*} (g : Grid ι) : Config ι × Config ι :=
  (fun l => (tile (g.1 l).1 (g.2.1 l) (g.2.2 l)).1,
   fun l => (tile (g.1 l).1 (g.2.1 l) (g.2.2 l)).2)

theorem shape_samples {ι : Type*} (g : Grid ι) : shapeOf (samples g) = g.1 := by
  funext l
  have hi := (g.2.1 l).isLt
  have hj := (g.2.2 l).isLt
  apply Prod.ext <;> simp only [shapeOf, samples, tile] <;> omega

theorem samples_injective {ι : Type*} : Function.Injective (samples (ι := ι)) := by
  rintro ⟨s,i,j⟩ ⟨s',i',j'⟩ h
  have hs := congrArg shapeOf h
  rw [shape_samples, shape_samples] at hs
  change s = s' at hs
  subst s'
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  suffices (i,j) = (i',j') by rw [this]
  apply Prod.ext <;> funext l <;> apply Fin.ext <;>
    have h₁' := congrFun h₁ l <;> have h₂' := congrFun h₂ l <;>
    simp only [samples, tile, Prod.mk.injEq] at h₁' h₂' ⊢ <;> omega

theorem samples_surjective {ι : Type*} : Function.Surjective (samples (ι := ι)) := by
  intro z
  let i : Row (shapeOf z) := fun l =>
    ⟨(z.1 l).1 + (z.2 l).1 - (shapeOf z l).1, by simp only [shapeOf]; omega⟩
  let j : Row (shapeOf z) := fun l =>
    ⟨(z.1 l).1 + (z.2 l).2 - (shapeOf z l).1, by simp only [shapeOf]; omega⟩
  refine ⟨⟨shapeOf z,i,j⟩, ?_⟩
  apply Prod.ext <;> funext l <;> apply Prod.ext <;>
    simp only [samples, tile, i, j, shapeOf] <;> omega

/-- The exact enumeration of pairs of signed multisets. -/
def sampleEquiv (ι : Type*) : Grid ι ≃ Config ι × Config ι :=
  Equiv.ofBijective samples ⟨samples_injective,samples_surjective⟩

def gridWeight (t : ι → ℝ) (s : ι → ℕ × ℕ) : ℝ :=
  ∏ l, t l ^ ((s l).2 + 2 * (s l).1)

def rowValue (a : ι → G) {s : ι → ℕ × ℕ} (i : Row s) : G :=
  ∑ l, (2 * ((i l).val : ℤ) - ((s l).2 : ℤ)) • a l

theorem samples_weight (t : ι → ℝ) (g : Grid ι) :
    weight t (samples g).1 * weight t (samples g).2 = gridWeight t g.1 := by
  unfold weight gridWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  rw [← pow_add]
  congr 1
  have hi := (g.2.1 l).isLt
  have hj := (g.2.2 l).isLt
  simp only [samples, tile]
  omega

theorem samples_add (a : ι → G) (g : Grid ι) :
    value a (samples g).1 + value a (samples g).2 = rowValue a g.2.1 := by
  unfold value rowValue
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← add_smul]
  congr 1
  have hi := (g.2.1 l).isLt
  have hj := (g.2.2 l).isLt
  simp only [samples, tile]
  omega

theorem samples_sub (a : ι → G) (g : Grid ι) :
    value a (samples g).1 - value a (samples g).2 = rowValue a g.2.2 := by
  unfold value rowValue
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← sub_smul]
  congr 1
  have hi := (g.2.1 l).isLt
  have hj := (g.2.2 l).isLt
  simp only [samples, tile]
  omega

end Unity.Correlation
end
