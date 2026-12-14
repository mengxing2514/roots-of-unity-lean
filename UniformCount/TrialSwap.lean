import UniformCount.TrialSwapBasic
import UniformCount.MeanCell

/-! Exchange on a product of posterior sample spaces. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C B : Type}

/-- The two worlds agree on the selected root observations. When a selected
source row moves to the other table, it also has the correct tag there. -/
structure CutFits [Mul G] (a : K) (z : S → K → G) (dR : R → Prop) (dU : R × K → Prop)
    (u : World R K S G C) (v : World R K S G B) : Prop where
  left : Aligned a dR dU u
  right : Aligned a dR dU v
  roots : ∀ i, dU i → shuffled a z u i = shuffled a z v i
  tagsLeft : ∀ i, dU i → u.2 (src a v i) = tags a u i
  tagsRight : ∀ i, dU i → v.2 (src a u i) = tags a v i

variable {a : K} {dR : R → Prop} {dU : R × K → Prop}

/-- Swap the chosen rows, slots and coin tosses. Nonaligned pairs are fixed. -/
def exchange (a : K) (dR : R → Prop) (dU : R × K → Prop)
    (x : BitDraw R K S G C × BitDraw R K S G B) :
    BitDraw R K S G C × BitDraw R K S G B :=
  if h : Aligned a dR dU x.1.1 ∧ Aligned a dR dU x.2.1 then
    (spliceDraw x.1 x.2 h.1 h.2, spliceDraw x.2 x.1 h.2 h.1)
  else x

theorem exchange_aligned (x : BitDraw R K S G C × BitDraw R K S G B)
    (hl : Aligned a dR dU x.1.1) (hr : Aligned a dR dU x.2.1) :
    exchange a dR dU x =
      (spliceDraw x.1 x.2 hl hr, spliceDraw x.2 x.1 hr hl) := by
  simp only [exchange, dite_eq_left (And.intro hl hr)]

theorem exchange_involutive (a : K) (dR : R → Prop) (dU : R × K → Prop) :
    Function.Involutive (exchange (S := S) (G := G) (C := C) (B := B) a dR dU) := by
  intro x
  by_cases h : Aligned a dR dU x.1.1 ∧ Aligned a dR dU x.2.1
  · rw [exchange_aligned x h.1 h.2,
      exchange_aligned _ (spliceWorld_aligned h.1 h.2) (spliceWorld_aligned h.2 h.1)]
    exact Prod.ext (spliceDraw_twice h.1 h.2) (spliceDraw_twice h.2 h.1)
  · have he : exchange a dR dU x = x := by simp [exchange, h]
    rw [he, he]

variable [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C] [Fintype B] [Mul G]
  {z : S → K → G} {w : World R K S G C} {w' : World R K S G B}

abbrev posterior (a : K) (z : S → K → G) (w : World R K S G C) :
    Finset (BitDraw R K S G C) :=
  prior a z w ×ˢ (univ : Finset (R → Bit))

theorem posterior_nonempty (a : K) (z : S → K → G) (w : World R K S G C) :
    (posterior a z w).Nonempty :=
  ⟨(w, 0), mem_product.mpr ⟨cell_mem _ (mem_univ w), mem_univ _⟩⟩

theorem posterior_iff {p : BitDraw R K S G C} :
    p ∈ posterior a z w ↔ obs a z p.1 = obs a z w := by
  simp only [posterior, prior, mem_product, mem_cell, mem_univ, true_and, and_true]

theorem exchange_mem
    (h : ∀ u ∈ prior a z w, ∀ v ∈ prior a z w', CutFits a z dR dU u v)
    (x : BitDraw R K S G C × BitDraw R K S G B)
    (hx : x ∈ posterior a z w ×ˢ posterior a z w') :
    exchange a dR dU x ∈ posterior a z w ×ˢ posterior a z w' := by
  obtain ⟨hp, hq⟩ := mem_product.mp hx
  have hc := h x.1.1 (mem_product.mp hp).1 x.2.1 (mem_product.mp hq).1
  rw [exchange_aligned x hc.left hc.right]
  apply mem_product.mpr
  exact ⟨posterior_iff.mpr ((spliceWorld_obs z hc.left hc.right hc.roots hc.tagsLeft).trans
    (posterior_iff.mp hp)), posterior_iff.mpr ((spliceWorld_obs z hc.right hc.left
      (fun i hi => (hc.roots i hi).symm) hc.tagsRight).trans (posterior_iff.mp hq))⟩

theorem mean_exchange
    (h : ∀ u ∈ prior a z w, ∀ v ∈ prior a z w', CutFits a z dR dU u v)
    (L : BitDraw R K S G C × BitDraw R K S G B → ℝ) :
    mean (posterior a z w ×ˢ posterior a z w') (fun x => L (exchange a dR dU x)) =
      mean (posterior a z w ×ˢ posterior a z w') L := by
  have hi := exchange_involutive (S := S) (G := G) (C := C) (B := B) a dR dU
  unfold mean
  congr 1
  exact sum_bij (fun x _ => exchange a dR dU x) (exchange_mem h)
    (fun _ _ _ _ he => hi.injective he)
    (fun x hx => ⟨exchange a dR dU x, exchange_mem h x hx, hi x⟩)
    (fun _ _ => rfl)

/-- The selected coordinates of the second posterior can replace those of the
first, without changing any statistic on the complementary coordinates. -/
theorem mean_next_cross
    (h : ∀ u ∈ prior a z w, ∀ v ∈ prior a z w', CutFits a z dR dU u v)
    (F H : (R × K → Bit) → ℝ)
    (hF : ∀ x y : R × K → Bit, (∀ i, dU i → x i = y i) → F x = F y)
    (hH : ∀ x y : R × K → Bit, (∀ i, ¬ dU i → x i = y i) → H x = H y) :
    mean (posterior a z w) (fun p => F (next a p) * H (next a p)) =
      mean (posterior a z w') (fun q => F (next a q)) *
        mean (posterior a z w) (fun p => H (next a p)) := by
  calc
    _ = mean (posterior a z w ×ˢ posterior a z w')
        (fun x => F (next a x.1) * H (next a x.1)) := by
      rw [mean_product (posterior a z w) (posterior a z w')]
      exact mean_congr fun _ _ => (mean_const (posterior_nonempty a z w') _).symm
    _ = mean (posterior a z w ×ˢ posterior a z w')
        (fun x => F (next a x.2) * H (next a x.1)) := by
      rw [← mean_exchange h (fun x => F (next a x.1) * H (next a x.1))]
      refine mean_congr fun x hx => ?_
      obtain ⟨hp, hq⟩ := mem_product.mp hx
      have hc := h x.1.1 (mem_product.mp hp).1 x.2.1 (mem_product.mp hq).1
      rw [exchange_aligned x hc.left hc.right]
      apply congrArg₂ (· * ·)
      · refine hF _ _ fun i hi => ?_
        exact (spliceDraw_next (p := x.1) (q := x.2) hc.left hc.right i).trans (ite_eq_left hi)
      · refine hH _ _ fun i hi => ?_
        exact (spliceDraw_next (p := x.1) (q := x.2) hc.left hc.right i).trans (ite_eq_right hi)
    _ = _ := by
      rw [mean_product]
      simp_rw [mean_mul_const]
      rw [mean_const_mul]

end UniformCount.Trial
