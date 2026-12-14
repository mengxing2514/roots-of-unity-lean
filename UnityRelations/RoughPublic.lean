module

public import UnityRelations.RoughGeometry
public import UnityRelations.RoughSample

@[expose] public section

/-! Construct the public centre list from the record alone, and prove
its size and the small-near-correlation condition. -/
namespace Unity.RoughPublic

open Finset CentreCover RoughGeometry
open scoped BigOperators Classical
noncomputable section

variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (C S bad : Finset X) (anchor : X) (R : ℝ) (g : X → X → ℝ)
  (v : X → V) (b fhat : X → V) (Vhat : X → ℝ) (τ ε : ℝ)

def far (x : X) : Finset X := S.filter (fun y => R < dist x y)

def high : Finset X := C.filter (fun x => τ < Vhat x)

def marked : Finset X := C.filter (fun x => 2*ε < ‖b x - fhat x‖)

def publicNodes : Finset X := insert anchor (bad ∪ high C Vhat τ ∪ marked C b fhat ε)

omit [PseudoMetricSpace X] [NormedSpace ℝ V] in
theorem anchor_mem : anchor ∈ publicNodes C bad anchor b fhat Vhat τ ε :=
  mem_insert_self ..

theorem near_far (x : X) :
    corr g v S x = corr g v (near S R x) x + corr g v (far S R x) x := by
  change (∑ y ∈ S, g x y • v y) = (∑ y ∈ S with dist x y ≤ R, g x y • v y) +
    ∑ y ∈ S with R < dist x y, g x y • v y
  rw [← sum_filter_add_sum_filter_not S (fun y => dist x y ≤ R)]
  simp only [not_le]

theorem small_near (hb : ∀ x ∈ C, b x = corr g v S x)
    (hs : ∀ x ∈ C, x ∉ bad → Vhat x ≤ τ → ‖fhat x - corr g v (far S R x) x‖ ≤ ε)
    (x : X) (hx : x ∈ C) (hw : x ∉ publicNodes C bad anchor b fhat Vhat τ ε) :
    ‖corr g v (near S R x) x‖ ≤ 3*ε := by
  have hh : x ∉ bad ∧ x ∉ high C Vhat τ ∧ x ∉ marked C b fhat ε := by
    have h : x ∉ bad ∪ high C Vhat τ ∪ marked C b fhat ε :=
      fun hm => hw (mem_insert_of_mem hm)
    simpa [not_or,and_assoc] using h
  have hV : Vhat x ≤ τ := by
    by_contra! hv
    exact hh.2.1 (mem_filter.mpr ⟨hx,hv⟩)
  have hE : ‖b x - fhat x‖ ≤ 2*ε := by
    by_contra! he
    exact hh.2.2 (mem_filter.mpr ⟨hx,he⟩)
  have he := hs x hx hh.1 hV
  have hN : corr g v (near S R x) x = (b x - fhat x) +
       (fhat x - corr g v (far S R x) x) := by
    rw [hb x hx,near_far S R g v]
    abel
  rw [hN]
  linarith only [norm_add_le (b x - fhat x) (fhat x - corr g v (far S R x) x),hE,he]

theorem marked_has_neighbour (hε : 0 ≤ ε) (hb : ∀ x ∈ C, b x = corr g v S x)
    (hs : ∀ x ∈ C, x ∉ bad → Vhat x ≤ τ → ‖fhat x - corr g v (far S R x) x‖ ≤ ε)
    (x : X) (hx : x ∈ marked C b fhat ε) (hbad : x ∉ bad)
    (hhigh : x ∉ high C Vhat τ) :
    ∃ y ∈ S, dist y x ≤ R := by
  by_contra! h
  obtain ⟨hxC,hm⟩ := mem_filter.mp hx
  have hV : Vhat x ≤ τ := by
    by_contra! hv
    exact hhigh (mem_filter.mpr ⟨hxC,hv⟩)
  have hF : far S R x = S := filter_eq_self.mpr (fun y hy => by simpa [dist_comm] using h y hy)
  have H := hs x hxC hbad hV
  rw [hF,← hb x hxC,norm_sub_rev] at H
  linarith

theorem public_count (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hb : ∀ x ∈ C, b x = corr g v S x)
    (hs : ∀ x ∈ C, x ∉ bad → Vhat x ≤ τ → ‖fhat x - corr g v (far S R x) x‖ ≤ ε)
    (hPos : ∀ x ∈ C, 0 ≤ Vhat x)
    (B : ℕ) (hB : ∀ y ∈ S, (C.filter (fun x => dist y x ≤ R)).card ≤ B) :
    ((publicNodes C bad anchor b fhat Vhat τ ε).card : ℝ) ≤
      1 + bad.card + (∑ x ∈ C,Vhat x)/τ + S.card*B := by
  let U := high C Vhat τ
  let M := marked C b fhat ε
  let ball (y : X) := C.filter (fun x => dist y x ≤ R)
  have hsub : bad ∪ U ∪ M ⊆ bad ∪ U ∪ S.biUnion ball := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ h
    · by_cases h₁ : x ∈ bad
      · exact mem_union_left _ (mem_union_left _ h₁)
      · by_cases h₂ : x ∈ U
        · exact mem_union_left _ (mem_union_right _ h₂)
        · obtain ⟨y,hy,hxy⟩ := marked_has_neighbour C S bad R g v b fhat Vhat τ ε
            hε hb hs x h h₁ h₂
          exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,(mem_filter.mpr ⟨(mem_filter.mp h).1,hxy⟩)⟩)
  have hU : (U.card : ℝ) ≤ (∑ x ∈ C,Vhat x)/τ := by
    apply (le_div_iff₀ hτ).mpr
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hPos x hx))
  have hball : (S.biUnion ball).card ≤ S.card * B :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hB)
  have H : (publicNodes C bad anchor b fhat Vhat τ ε).card ≤
      1 + bad.card + U.card + S.card*B := by
    unfold publicNodes
    have ha := card_insert_le anchor (bad ∪ U ∪ M)
    have hsub' := card_le_card hsub
    have h₁ := card_union_le (bad ∪ U) (S.biUnion ball)
    have h₂ := card_union_le bad U
    change (insert anchor (bad ∪ U ∪ M)).card ≤ _
    omega
  exact (by exact_mod_cast H : ((publicNodes C bad anchor b fhat Vhat τ ε).card : ℝ) ≤
      1+bad.card+U.card+S.card*B).trans (by linarith)

end
end Unity.RoughPublic
