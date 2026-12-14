module

public import UnityRelations.HeightTailDefs
public import UnityRelations.MiddleGoal
public import UnityRelations.MiddleFlagsRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# From the middle induction to the final row count

Choose one labelled witness for each array of root multisets. Starting
with no registers, the node estimate retains a nonempty family on which
every row is known. Since the samples are the arrays themselves, the
retained family has just one element.
-/

@[expose] public section
noncomputable section
namespace Unity.HeightAssembly
open Finset Unity.HeightModuli Unity.MiddleScan Unity.LeafBook
open scoped Classical

def UniformNode : Prop :=
  ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ H N : ℕ,
    1 ≤ H → H ≤ 2^r → 2 ≤ N →
      MiddleGoal.Node A (K + Real.log (Real.log (2 * ((2^r : ℕ) : ℝ)))) K r H
        (n (2^r) N) (m (2^r) N) (d (2^r) N)

private theorem singleton {ι : Type} {H : ℕ} (V : Batch (ι → Multiset ℂ) H)
    (L : (ι → Multiset ℂ) → ι → Row)
    (hr : ∀ x ∈ V.s, ∀ i, (L x i).map Prod.fst = x i)
    (hk : ∀ i, KnownRow V.s V.book (fun x => L x i)) :
    V.s.card = 1 := by
  refine le_antisymm (card_le_one.mpr ?_) (Finset.card_pos.mpr V.ne)
  intro x hx y hy
  funext i
  obtain ⟨T, ht⟩ := (hk i).roots
  exact (hr x hx i).symm.trans ((ht x hx).trans ((ht y hy).symm.trans (hr y hy i)))

private theorem from_node {A K : ℝ} {r H N : ℕ} (ha : 0 ≤ A) (hr : 1 ≤ r)
    (hh : H ≤ 2^r)
    (h : MiddleGoal.Node A (K + Real.log (Real.log (2 * ((2^r : ℕ) : ℝ)))) K r H
      (n (2^r) N) (m (2^r) N) (d (2^r) N)) :
    HeightTail.TailBound (Real.exp (2*A+2*K)) (2^r) H N := by
  intro ι _ g hg hgpow E he hlen β F hf
  let P : ℕ := 2^r
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast Batch.power_ge hr
  have hl : 0 < Real.log (2 * (P : ℝ)) := Real.log_pos (by linarith)
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero]
    exact pow_nonneg (mul_nonneg (Real.exp_pos _).le hl.le) _
  choose! L hL using hf
  let U := Batch.start H F hne
  have hproj (x) (hx : x ∈ U.s) (i) :
      MiddleRoutes.projected (m P N) (d P N) (L x i) = E i := by
    rw [← (hL x hx).2.1 i, ← (hL x hx).1 i, Multiset.map_map]
    rfl
  have hwidth (x) (hx : x ∈ U.s) : MiddleGoal.width (L x) = N-1 := by
    refine Eq.trans (sum_congr rfl ?_) hlen
    intro i _
    rw [← hproj x hx i, MiddleRoutes.projected, Multiset.card_map]
  obtain ⟨V, hv, hknown, hscore⟩ := h U g hg hgpow E he L (fun x hx i => (hproj x hx i).le)
    (fun x hx => (hL x hx).2.2.1) (fun x hx => (hL x hx).2.2.2.1)
    (fun _ => 0) β (fun x hx => by simpa only [form, mul_zero, sum_const_zero, zero_add]
      using (hL x hx).2.2.2.2)
  have hcard := singleton V L (fun x hx => (hL x (hv.1 hx)).1) hknown
  obtain ⟨x, hx⟩ := V.ne
  obtain ⟨hsize, hbound⟩ := hscore x hx
  have hu : U.book.size = 0 := Fintype.card_fin 0
  have hstart : U.score A r = Real.log F.card := Batch.start_score A r H F hne
  have hm : MiddleRoutes.mass E = N-1 := hlen
  rw [hu, zero_add, hwidth x (hv.1 hx)] at hsize
  rw [hstart, Batch.score, hcard, Nat.cast_one, Real.log_one, zero_add,
    hwidth x (hv.1 hx), hm] at hbound
  have hcost : V.cost A r ≤ A * (2 * ((N-1 : ℕ) : ℝ)) :=
    (V.cost_le ha hr hh).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) (by norm_num)) ha)
  have hlog : Real.log F.card ≤ ((N-1 : ℕ) : ℝ) *
      (2*A+2*K + Real.log (Real.log (2 * ((2^r : ℕ) : ℝ)))) := by
    linarith only [hcost, hbound]
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hfinal := (Real.log_le_iff_le_exp hpos).mp hlog
  rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log hl] at hfinal
  exact hfinal

theorem to_tail (h : UniformNode) : HeightTail.Uniform := by
  obtain ⟨A, K, hA, hK, r₀, hn⟩ := h
  refine ⟨Real.exp (2*A+2*K), Real.one_le_exp_iff.mpr (by positivity), max 1 r₀, ?_⟩
  intro r hr H N hH hh hN
  obtain ⟨hr₁, hr₀⟩ := max_le_iff.mp hr
  exact from_node hA hr₁ hh (hn r hr₀ H N hH hh hN)

end Unity.HeightAssembly
