module

public import UnityRelations.LeafTuplesDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring collisions to the row sum vector

The sample index keeps its multiplicity. On each fibre of a coarsening
we apply Cauchy–Schwarz to these multiplicities before summing over the
values of the coarser sample.
-/

@[expose] public section
noncomputable section
namespace Unity.LeafTuples
open Unity.LeafEnergy Unity.MiddleScan Finset Real
open scoped Classical

variable {α V W : Type*} [Fintype α] {ι : Type} [Fintype ι]

theorem pairs_transfer (f : α → V) (t : V → W) {M : ℝ}
    (h : ∀ z : W, ∀ S : Finset V, (∀ v ∈ S, v ∈ Set.range f ∧ t v = z) →
      (S.card : ℝ) ≤ M) :
    (pairs (t ∘ f) : ℝ) ≤ M * pairs f := by
  let T := univ.image f
  let U := univ.image (t ∘ f)
  let S := fun z => T.filter fun v => t v = z
  have hh (z) : hits (t ∘ f) z = ∑ v ∈ S z, hits f v := by
    rw [sum_hits, hits]
    have he : (univ.filter fun i => (t ∘ f) i = z) =
        (univ.filter fun i => f i ∈ S z) := by
      ext i
      simp only [S, T, Function.comp_apply, mem_filter, mem_univ, true_and]
      exact ⟨fun hi => ⟨mem_image_of_mem _ (mem_univ _), hi⟩, fun hi => hi.2⟩
    rw [he]
  have hb (z) : ((S z).card : ℝ) ≤ M := by
    apply h z
    intro v hv
    obtain ⟨ht, he⟩ := mem_filter.mp hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact ⟨Set.mem_range_self i, he⟩
  have hu : ∀ v ∈ T, t v ∈ U := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem (t ∘ f) (mem_univ i)
  rw [pairs_eq_sum_sq, pairs_eq_sum_sq]
  calc
    _ ≤ ∑ z ∈ U, M * ∑ v ∈ S z, hits f v ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hh]
      exact (cs_card _ _).trans (mul_le_mul_of_nonneg_right (hb z) (by positivity))
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x => M * x) (Finset.sum_fiberwise_of_maps_to hu
        (fun v => hits f v ^ 2))

variable {n d H m P q : ℕ} {C D : ℝ}

omit [Fintype α] in
theorem draw_target (L : α → ι → Row) (g : ι → ℂ) (β : ℂ) (q : ℕ) :
    draw (target L g β) q =
      (fun v : ι → ℂ => q • β - ∑ i, g i * v i) ∘ draw (rowSums L) q := by
  funext u
  simp only [draw, target, rowSums, LeafHeavy.sums, Function.comp_apply,
    Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem collision_transfer (hG : LeafGeometry.Bound C P) (hC : 0 ≤ C)
    (hn : Squarefree n) (hd : Squarefree d) (hc : n.Coprime d)
    (hnp : ∀ p ∈ n.primeFactors, P ^ 20 < p) (hdp : ∀ p ∈ d.primeFactors, p ≤ P)
    (hH : H ≤ P) (hq : q ≤ P) (hι : Fintype.card ι ≤ m)
    (g : ι → ℂ) (hi : Function.Injective g) (hg : ∀ i, (g i)^n = 1)
    (L : α → ι → Row) (hL : ∀ x, LeafHeavy.Valid d H m (L x))
    (S : Finset (LeafHeavy.Entry ι)) (hs : ∀ x, LeafHeavy.R P (L x) = S)
    (β : ℂ) (hcol : exp (-D) ≤ collision (target L g β) q) :
    exp (-(D + 2 * C * m)) ≤ collision (rowSums L) q := by
  let f := draw (rowSums L) q
  let t := fun v : ι → ℂ => q • β - ∑ i, g i * v i
  have hsize (z : ℂ) (A : Finset (ι → ℂ))
      (ha : ∀ v ∈ A, v ∈ Set.range f ∧ t v = z) :
      (A.card : ℝ) ≤ exp (2 * C * m) := by
    refine LeafHeavy.qsum_bound hG hC hn hd hc hnp hdp hH hq hι g hi hg
      (fun _ => S) A (q • β - z) ?_ ?_
    · intro v hv
      rw [← (ha v hv).2]
      exact (sub_sub_cancel _ _).symm
    · intro v hv
      obtain ⟨u, rfl⟩ := (ha v hv).1
      exact ⟨fun j => L (u j), fun j => ⟨hL _, hs _⟩, rfl⟩
  have hpair := pairs_transfer f t hsize
  change (pairs ((fun v : ι → ℂ => q • β - ∑ i, g i * v i) ∘ draw (rowSums L) q) : ℝ) ≤
    exp (2 * C * m) * pairs (draw (rowSums L) q) at hpair
  rw [← draw_target] at hpair
  rw [show -(D + 2 * C * m) = -D - 2 * C * m by ring, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
  refine hcol.trans ?_
  unfold collision
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hpair (by positivity)

end Unity.LeafTuples
end
