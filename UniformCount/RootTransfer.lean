import UniformCount.RootTransferRows
import Mathlib.Data.Set.Card

/-!
An arbitrary finite family of solutions lies in one root group. A bound which
holds at every positive order therefore bounds the complete set of solutions,
without assuming its finiteness in advance.
-/

namespace UniformCount

noncomputable section

/-- The original problem with a specified coordinate fixed to one. -/
def solutionSetAt {k : ℕ} (a : Fin k → ℂ) (last : Fin k) : Set (Fin k → ℂ) :=
  { z | (∀ i, ∃ m : ℕ, 0 < m ∧ z i ^ m = 1) ∧ z last = 1 ∧ ValidRow a z }

/-- All complex root solutions in n+1 positions, normalized in the last position. -/
def solutionSet {n : ℕ} (a : Fin (n+1) → ℂ) : Set (Fin (n+1) → ℂ) :=
  solutionSetAt a (Fin.last n)

/-- The same solution set written for k ≥ 2 with indices from 0 through k−1. -/
def solutionsOfSize {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℂ) : Set (Fin k → ℂ) :=
  solutionSetAt a ⟨k-1, by omega⟩

/-- The product of finitely many positive orders is a positive common order.
The empty family is allowed. -/
theorem family_common_order {α ι : Type} [Fintype α] [Fintype ι]
    (z : α → ι → ℂ) (h : ∀ x i, ∃ p : ℕ, 0 < p ∧ z x i ^ p = 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ x i, z x i ^ m = 1 := by
  choose p hp heq using h
  refine ⟨∏ x, ∏ i, p x i, Finset.prod_pos (fun x _ =>
    Finset.prod_pos (fun i _ => hp x i)), ?_⟩
  intro x i
  have hdiv : p x i ∣ ∏ y, ∏ j, p y j :=
    dvd_trans (Finset.dvd_prod_of_mem (p x) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun y => ∏ j, p y j) (Finset.mem_univ x))
  obtain ⟨d, hd⟩ := hdiv
  rw [hd, pow_mul, heq, one_pow]

variable {n : ℕ} (a : Fin (n+1) → ℂ)

/-- A fixed-order solution gives a solution in complex numbers. -/
def rootSolutionEmbedding (m : ℕ) [NeZero m] :
    RootSolution a m ↪ solutionSet a where
  toFun z := ⟨rootHom m ∘ z.val, fun i => ⟨m, NeZero.pos m, rootHom_pow (z.val i)⟩,
    by rw [Function.comp_apply, z.property.1, map_one], z.property.2⟩
  inj' := by
    intro z w h
    apply Subtype.ext
    funext i
    exact rootHom_injective m (congrFun (congrArg Subtype.val h) i)

/-- A finite subset embeds into the solutions at one order, preserving every
coordinate of every member. -/
theorem finite_solution_embedding {s : Set (Fin (n+1) → ℂ)}
    (hs : s ⊆ solutionSet a) (hf : s.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∃ e : s ↪ RootSolution a m,
      ∀ z : s, ∀ i, rootHom m ((e z).val i) = z.val i := by
  let := hf.fintype
  obtain ⟨m, hm, hpow⟩ := family_common_order (fun z : s => z.val)
    (fun z => (hs z.property).1)
  let : NeZero m := ⟨hm.ne'⟩
  have hex (z : s) (i : Fin (n+1)) : ∃ x : rootsOfUnity m ℂ, rootHom m x = z.val i :=
    mem_range_rootHom_iff.mpr (hpow z i)
  choose w hw using hex
  have hsol (z : s) : w z (Fin.last n) = 1 ∧ ValidRow a (rootHom m ∘ w z) := by
    constructor
    · apply rootHom_injective m
      rw [hw, map_one]
      exact (hs z.property).2.1
    · have he : rootHom m ∘ w z = z.val := funext (hw z)
      rw [he]
      exact (hs z.property).2.2
  let f : s → RootSolution a m := fun z => ⟨w z, hsol z⟩
  have hinj : Function.Injective f := by
    intro z y h
    apply Subtype.ext
    funext i
    rw [← hw z i, ← hw y i]
    exact congrArg (rootHom m) (congrFun (congrArg Subtype.val h) i)
  exact ⟨m, hm, ⟨f, hinj⟩, hw⟩

/-- A uniform bound over all positive orders bounds the full solution set. -/
theorem solutionSet_bound (b : ℕ)
    (h : ∀ (m : ℕ) [NeZero m], Fintype.card (RootSolution a m) ≤ b) :
    (solutionSet a).Finite ∧ (solutionSet a).ncard ≤ b := by
  have hsub (s : Set (Fin (n+1) → ℂ)) (hs : s ⊆ solutionSet a) (hf : s.Finite) :
      s.ncard ≤ b := by
    let := hf.fintype
    obtain ⟨m, hm, e, _⟩ := finite_solution_embedding a hs hf
    let : NeZero m := ⟨hm.ne'⟩
    rw [← Set.fintypeCard_eq_ncard]
    exact (Fintype.card_le_of_embedding e).trans (h m)
  have hfin : (solutionSet a).Finite := by
    by_contra hinf
    obtain ⟨s, hs, hf, heq⟩ := Set.Infinite.exists_subset_ncard_eq hinf (b+1)
    have := hsub s hs hf
    omega
  exact ⟨hfin, hsub _ (Set.Subset.rfl) hfin⟩

/-- This reduction is reversible, with exactly the same numerical bound. -/
theorem solutionSet_bound_iff (b : ℕ) :
    (solutionSet a).Finite ∧ (solutionSet a).ncard ≤ b ↔
      ∀ (m : ℕ) [NeZero m], Fintype.card (RootSolution a m) ≤ b := by
  refine ⟨?_, solutionSet_bound a b⟩
  rintro ⟨hf, hb⟩ m hm
  let := hf.fintype
  rw [← Set.fintypeCard_eq_ncard] at hb
  exact (Fintype.card_le_of_embedding (rootSolutionEmbedding a m)).trans hb

/-- Once finiteness is known, all solutions occur at one positive order. -/
theorem solutionSet_exact_order (hf : (solutionSet a).Finite) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (RootSolution a m ≃ solutionSet a) := by
  obtain ⟨m, hm, e, he⟩ := finite_solution_embedding a Set.Subset.rfl hf
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨m, hm, ⟨Equiv.ofBijective (rootSolutionEmbedding a m)
    ⟨(rootSolutionEmbedding a m).injective, ?_⟩⟩⟩
  intro z
  exact ⟨e z, Subtype.ext (funext (he z))⟩

/-- Extending the order by divisibility preserves the underlying complex tuple. -/
def rootSolutionOfDvd {m M : ℕ} (hd : m ∣ M) :
    RootSolution a m ↪ RootSolution a M where
  toFun z :=
    ⟨fun i => ⟨(z.val i).val, rootsOfUnity_le_of_dvd hd (z.val i).property⟩,
      by
        apply rootHom_injective M
        change rootHom m (z.val (Fin.last n)) = rootHom M 1
        rw [z.property.1, map_one, map_one],
      z.property.2⟩
  inj' := by
    intro z w h
    apply Subtype.ext
    funext i
    exact rootHom_injective m (congrArg (rootHom M) (congrFun (congrArg Subtype.val h) i))

/-- It suffices to count orders divisible by any chosen positive integer L. -/
theorem solutionSet_bound_multiples (b L : ℕ) (hL : 0 < L)
    (h : ∀ (m : ℕ) [NeZero m], L ∣ m → Fintype.card (RootSolution a m) ≤ b) :
    (solutionSet a).Finite ∧ (solutionSet a).ncard ≤ b := by
  apply solutionSet_bound a b
  intro m hm
  let : NeZero (m * L) := ⟨mul_ne_zero hm.out hL.ne'⟩
  exact (Fintype.card_le_of_embedding (rootSolutionOfDvd a (dvd_mul_right m L))).trans
    (h (m * L) (dvd_mul_left L m))

/-- The transfer with the original quantifiers, including fixed nonzero complex
coefficients and an arbitrary numerical bound depending only on k. -/
theorem solutionsOfSize_bound (b : ℕ → ℕ)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ a : Fin (n+1) → ℂ, (∀ i, a i ≠ 0) →
      ∀ (m : ℕ) [NeZero m], Fintype.card (RootSolution a m) ≤ b (n+1))
    (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℂ) (ha : ∀ i, a i ≠ 0) :
    (solutionsOfSize hk a).Finite ∧ (solutionsOfSize hk a).ncard ≤ b k := by
  cases k with
  | zero => omega
  | succ n => exact solutionSet_bound a _ (h n (by omega) a ha)

end

end UniformCount
