module

public import UnityRelations.MiddleFlagsRows
public import UnityRelations.RowSpacePeel
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The recovered B roots span all possible retired sums after multiplication
by their known prefix coefficients. The coefficients of the roots may vary. -/

@[expose] public section
noncomputable section
namespace Unity.MiddleRetire
open Finset Unity.MiddleScan Unity.LeafBook
open scoped Classical

variable {α ι : Type} {D : ℕ} {C ρ : ℝ}

private def rational (z : Letter) : ℂ × ℚ := (z.1,z.2)

private theorem rational_value (R : Row) : RowSpace.total (R.map rational) = value R := by
  simp only [RowSpace.total,value,Multiset.map_map,Function.comp_def,rational,
    Rat.smul_def,Rat.cast_intCast]

/-- The integer occurrence list gives a rational witness without losing
the nonvanishing of any nonempty submultiset. -/
theorem rational_row (R : Row) (W : Submodule ℚ ℂ) (hp : ∀ z ∈ R, z.1 ^ D = 1)
    (hn : NoZero R) (hv : value R ∈ W) : RowSpace.Row D W (R.map Prod.fst) := by
  refine ⟨?_,R.map rational,?_,by rw [rational_value]; exact hv,?_⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hz
    exact hp v hv
  · rw [Multiset.map_map]
    rfl
  · intro T ht hne
    obtain ⟨P,Q,hpq,he⟩ := RowSpace.split_map rational ht
    have hP : P ≤ R := Multiset.le_iff_exists_add.mpr ⟨Q,hpq⟩
    rw [← he,rational_value]
    exact hn P hP (fun h => hne (by rw [← he,h,Multiset.map_zero]))

private theorem value_mem (W : Submodule ℚ ℂ) (R : Row) (h : ∀ z ∈ R, z.1 ∈ W) :
    value R ∈ W := by
  rw [← rational_value]
  refine RowSpace.total_mem_span _ _ ?_
  intro z hz
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hz
  exact h v hv

/-- A common dimension bound for one fixed positive or zero length. -/
theorem roots_bound (s : Finset α) (hs : s.Nonempty) (U : Book α)
    (J : Finset ι) (g : ι → ℂ) (B : α → ι → Row) (R : α → Row) (n : ℕ)
    (hB : ∀ j ∈ J, KnownRow s U (fun w => B w j))
    (hp : ∀ w ∈ s, ∀ z ∈ R w, z.1 ^ D = 1) (hn : ∀ w ∈ s, NoZero (R w))
    (hv : ∀ w ∈ s, value (R w) = ∑ j ∈ J, g j * value (B w j))
    (hl : ∀ w ∈ s, (∑ j ∈ J, (B w j).card) ≤ (R w).card)
    (hsize : ∀ w ∈ s, (R w).card = n)
    (hC : 1 ≤ C) (hρ : 1 ≤ ρ) (hb : RowSpace.Bound C D ρ) :
    ((s.image (fun w => (R w).map Prod.fst)).card : ℝ) ≤ C^(2*n) * ρ^n := by
  obtain ⟨a,ha⟩ := hs
  let F := fun j => (B a j).map Prod.fst
  let G := ∑ j ∈ J, (F j).map (fun z => g j * z)
  let W := Submodule.span ℚ (G.toFinset : Set ℂ)
  have hG : G.card ≤ n := by
    simp only [G,F,Multiset.card_sum,Multiset.card_map]
    exact (hl a ha).trans_eq (hsize a ha)
  have hdim : Module.finrank ℚ W ≤ n :=
    (finrank_span_finset_le_card (R := ℚ) G.toFinset).trans (G.toFinset_card_le.trans hG)
  have hval (w : α) (hw : w ∈ s) : value (R w) ∈ W := by
    rw [hv w hw]
    refine Submodule.sum_mem W ?_
    intro j hj
    obtain ⟨P,hP⟩ := (hB j hj).roots
    have hf : (B w j).map Prod.fst = F j := (hP w hw).trans (hP a ha).symm
    rw [← value_digit]
    refine value_mem W _ ?_
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hz
    have hmem : v.1 ∈ F j := hf ▸ Multiset.mem_map_of_mem Prod.fst hv
    refine Submodule.subset_span (Multiset.mem_toFinset.mpr (Multiset.mem_sum.mpr ?_))
    exact ⟨j,hj,Multiset.mem_map_of_mem (fun x => g j * x) hmem⟩
  let : Module.Finite ℚ W := by unfold W; infer_instance
  refine le_trans (hb W n _ ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC (by omega)) (pow_nonneg (zero_le_one.trans hρ) _))
  intro P hP
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hP
  exact ⟨by rw [Multiset.card_map,hsize w hw],
    rational_row (R w) W (hp w hw) (hn w hw) (hval w hw)⟩

end Unity.MiddleRetire
end
