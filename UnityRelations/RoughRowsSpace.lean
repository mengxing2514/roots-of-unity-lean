module

public import UnityRelations.RoughRowsLabel

@[expose] public section

/-!
# The affine constraint on all row sums

Apply a coordinate map for the independent projections to the entire
equation. Only the coefficients of the exceptional occurrences are
unknown in the resulting vector of targets.
-/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Unity.RowSpace Finset Module Submodule
open scoped Classical

variable {n d : ℕ} {B : Finset ℂ} {L : Multiset Label}
  {l : B → ℂ →ₗ[ℚ] ℂ} {E M : Multiset ℂ}

private theorem takeRow_cons (n d : ℕ) (z : ℂ) (p : Label) (L : Multiset Label) :
    total (takeRow n d z (p ::ₘ L)) =
      (if proj n d p.1 = z then (p.2 : ℂ) * proj d n p.1 else 0) +
        total (takeRow n d z L) := by
  by_cases h : proj n d p.1 = z <;>
    simp [takeRow,h,total,reduce,Rat.smul_def]

private theorem exceptions_cons (n d : ℕ) (B : Finset ℂ) (p : Label) (L : Multiset Label) :
    exceptions n d B (p ::ₘ L) =
      if proj n d p.1 ∈ B then exceptions n d B L else p ::ₘ exceptions n d B L := by
  by_cases h : proj n d p.1 ∈ B <;> simp [exceptions,h]

theorem apply_split (n d : ℕ) (hl : ∀ i j : B, l i j.val = if i = j then 1 else 0)
    (i : B) (L : Multiset Label) :
    applied n d (l i) L =
      total (takeRow n d i.val L) + applied n d (l i) (exceptions n d B L) := by
  induction L using Multiset.induction_on with
  | empty => simp [applied,takeRow,total,exceptions]
  | cons p L ih =>
    rw [applied_cons,exceptions_cons,takeRow_cons,ih]
    by_cases h : proj n d p.1 = i.val
    · have hm : proj n d p.1 ∈ B := h.symm ▸ i.property
      rw [ite_eq_left hm,ite_eq_left h,transformed,h,hl i i,ite_eq_left rfl,one_mul,add_assoc]
    rw [ite_eq_right h,zero_add]
    by_cases hm : proj n d p.1 ∈ B
    · let j : B := ⟨proj n d p.1,hm⟩
      have hne : i ≠ j := fun he => h (congrArg Subtype.val he.symm)
      have hz : l i (proj n d p.1) = 0 := (hl i j).trans (ite_eq_right hne)
      rw [ite_eq_left hm,transformed,hz,zero_mul,mul_zero,zero_add]
    · rw [ite_eq_right hm,applied_cons,add_left_comm]

def column (n d : ℕ) (l : B → ℂ →ₗ[ℚ] ℂ) (z : ℂ) : B → ℂ :=
  fun i => transformed n d (l i) z

def space (n d : ℕ) (l : B → ℂ →ₗ[ℚ] ℂ) (E : Multiset ℂ) : Submodule ℚ (B → ℂ) :=
  span ℚ (↑(E.toFinset.image (column n d l)) : Set (B → ℂ))

theorem space_rank (n d : ℕ) (l : B → ℂ →ₗ[ℚ] ℂ) (E : Multiset ℂ) :
    finrank ℚ (space n d l E) ≤ E.card :=
  (finrank_span_finset_le_card (R := ℚ) (E.toFinset.image (column n d l))).trans
    (card_image_le.trans E.toFinset_card_le)

theorem space_mem (n d : ℕ) (l : B → ℂ →ₗ[ℚ] ℂ)
    (he : ∀ p ∈ L, p.1 ∈ E) : (fun i => applied n d (l i) L) ∈ space n d l E := by
  induction L using Multiset.induction_on with
  | empty =>
    have hz : (fun i => applied n d (l i) 0) = 0 := by ext i; simp [applied]
    rw [hz]
    exact (space n d l E).zero_mem
  | cons p L ih =>
    have hv : column n d l p.1 ∈ space n d l E := by
      apply Submodule.subset_span
      exact mem_image_of_mem _ (Multiset.mem_toFinset.mpr (he p (Multiset.mem_cons_self ..)))
    have ht : (fun i => applied n d (l i) (p ::ₘ L)) =
        p.2 • column n d l p.1 + (fun i => applied n d (l i) L) := by
      funext i
      rw [applied_cons,Pi.add_apply,Pi.smul_apply,Rat.smul_def]
      rfl
    rw [ht]
    exact (space n d l E).add_mem ((space n d l E).smul_mem _ hv)
      (ih fun q hq => he q (Multiset.mem_cons_of_mem hq))

theorem Valid.affine (h : Valid n d M) (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hl : ∀ i j : B, l i j.val = if i = j then 1 else 0) (ho : outside n d B M = E) :
    RowsAt d (space n d l E) (fun i => l i 1) (rows n d B M) := by
  obtain ⟨hr,L,hm,ht,hf⟩ := h
  have hL (p : Label) (hp : p ∈ L) : p.1 ^ (n*d) = 1 :=
    hr p.1 (hm ▸ Multiset.mem_map_of_mem Prod.fst hp)
  have hE : (exceptions n d B L).map Prod.fst = E := by
    rw [exceptions_roots,hm,ho]
  refine ⟨fun i => takeRow n d i.val L,?_,rows_pow hc hr,
    fun i => takeRow_free hc hL hf i.val,?_⟩
  · intro i
    rw [takeRow_roots,hm]
  · have he : (fun i : B => total (takeRow n d i.val L)) - (fun i => l i 1) =
        -(fun i => applied n d (l i) (exceptions n d B L)) := by
      funext i
      rw [Pi.sub_apply,Pi.neg_apply,← applied_one hn hd hc hL ht (l i),apply_split n d hl]
      exact sub_add_cancel_left _ _
    rw [he]
    exact (space n d l E).neg_mem (space_mem n d l fun p hp =>
      hE ▸ Multiset.mem_map_of_mem Prod.fst hp)

end Unity.RoughRows
end
