module

public import UnityRelations.PrimeDivisor
public import UnityRelations.RectanglePartition
public import UnityRelations.ShiftCover
public import UnityRelations.ActualTransfer
public import Mathlib.Data.Finset.Sort

@[expose] public section

open Finset Real
open scoped BigOperators
namespace Unity.ActualRectangles
open CyclotomicBox
noncomputable section
set_option maxHeartbeats 500000

variable (S : Finset ℕ)

def descending (i : Fin S.card) : ℕ := S.orderEmbOfFin rfl i.rev

def axes (i : Fin S.card) : ℕ := descending S i - 1

def size (i : Fin S.card) : ℕ := PrimeDivisor.intervalSize (descending S i)

def block (c : Fin 2) (i : Fin S.card) : Finset (Fin (axes S i+1)) :=
  ShiftCover.interval (axes S i) (size S i) (c.val*size S i)

def rectangle (c : Fin 2) : Set (Digits (axes S)) := RectangleBasis.rect (axes S) (block S c)

theorem prime_mem (i : Fin S.card) : descending S i ∈ S :=
  Finset.orderEmbOfFin_mem _ _ _

theorem prime (hS : PrimeDivisor.legal S) (i : Fin S.card) :
    (descending S i).Prime := (hS _ (prime_mem S i)).1

theorem five (hS : PrimeDivisor.legal S) (i : Fin S.card) :
    5 ≤ descending S i := (hS _ (prime_mem S i)).2.1

theorem axes_succ (hS : PrimeDivisor.legal S) (i : Fin S.card) :
    axes S i + 1 = descending S i := Nat.sub_add_cancel (by have := five S hS i; omega)

theorem descending_anti : StrictAnti (descending S) :=
  (S.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti

theorem descending_injective : Function.Injective (descending S) :=
  (descending_anti S).injective

theorem descending_image : univ.image (descending S) = S := by
  ext p
  simp only [mem_image,mem_univ,true_and]
  refine ⟨fun ⟨i,hi⟩ => hi ▸ prime_mem S i,fun hp => ?_⟩
  obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨p,hp⟩
  exact ⟨i.rev,by simpa [descending, ← coe_orderIsoOfFin_apply] using congrArg Subtype.val hi⟩

theorem axes_prime (hS : PrimeDivisor.legal S) : ∀ i, (axes S i+1).Prime := by
  intro i
  rw [axes_succ S hS]
  exact prime S hS i

theorem axes_coprime (hS : PrimeDivisor.legal S) :
    ∀ i j, i ≠ j → (axes S i+1).Coprime (axes S j+1) := by
  intro i j hij
  rw [axes_succ S hS,axes_succ S hS]
  exact (Nat.coprime_primes (prime S hS i) (prime S hS j)).mpr ((descending_injective S).ne hij)

theorem order_eq_modulus (hS : PrimeDivisor.legal S) :
    CyclotomicRank.order (axes S) = PrimeDivisor.modulus S := by
  unfold CyclotomicRank.order PrimeDivisor.modulus
  simp_rw [axes_succ S hS]
  calc
    _ = ∏ p ∈ univ.image (descending S), p := (prod_image (descending_injective S).injOn).symm
    _ = _ := by rw [descending_image S]

theorem size_bounds (hS : PrimeDivisor.legal S) (i : Fin S.card) :
    2 * size S i ≤ axes S i + 1 ∧ axes S i + 1 ≤ 24*(size S i-1) := by
  rw [axes_succ S hS]
  exact PrimeDivisor.interval_bounds _ (five S hS i)

theorem interval_valid (hS : PrimeDivisor.legal S) (c : Fin 2) (i : Fin S.card) :
    c.val*size S i + size S i ≤ axes S i+1 := by
  have hh := (size_bounds S hS i).1
  have hle : c.val ≤ 1 := by omega
  have hh' := Nat.mul_le_mul_right (size S i) hle
  omega

theorem block_card (hS : PrimeDivisor.legal S) (c : Fin 2) (i : Fin S.card) :
    (block S c i).card = size S i := ShiftCover.interval_card (interval_valid S hS c i)

theorem block_lt (hS : PrimeDivisor.legal S) (c : Fin 2) (i : Fin S.card) :
    (block S c i).card < axes S i+1 := by
  rw [block_card S hS]
  have hh := (size_bounds S hS i).1
  have ha : 2 ≤ size S i := le_max_left _ _
  omega

theorem rectangle_disjoint (hN : S.Nonempty) : Disjoint (rectangle S 0) (rectangle S 1) := by
  have hk := Finset.card_pos.mpr hN
  let i : Fin S.card := ⟨0,hk⟩
  apply Set.disjoint_left.mpr
  intro t h0 h1
  have hl : t i ∈ block S 0 i := h0 i
  have hr : t i ∈ block S 1 i := h1 i
  simp only [block,ShiftCover.interval,mem_filter,mem_univ,true_and,Fin.val_zero,Fin.val_one,
    Nat.zero_mul,Nat.one_mul,zero_le,zero_add] at hl hr
  omega

theorem before_eq_image (i : Fin S.card) :
    PrimeDivisor.before S (descending S i) =
      (univ.filter (fun j : Fin S.card => i < j)).image (descending S) := by
  ext p
  simp only [PrimeDivisor.before,mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hp,hp'⟩
    have hm : p ∈ univ.image (descending S) := (descending_image S).symm ▸ hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact ⟨j,(descending_anti S).lt_iff_gt.mp hp',rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨prime_mem S j, descending_anti S hj⟩

theorem survival (hS : PrimeDivisor.legal S) (c : Fin 2) (i : Fin S.card) :
    (1 - 1 / ((axes S i + 1 - (block S c i).card : ℕ) : ℝ)) *
      (∏ j ∈ (univ.filter (fun j : Fin S.card => i < j)),
        (1 - 1 / ((axes S j + 1 : ℕ) : ℝ))) ≥ 1/2 := by
  have hg := PrimeDivisor.survival_bound hS (prime_mem S i)
    (a := size S i) (by simpa only [axes_succ S hS] using (size_bounds S hS i).1)
  rw [block_card S hS,axes_succ S hS]
  have ha : size S i ≤ descending S i := by
    have hh := (size_bounds S hS i).1
    rw [axes_succ S hS] at hh
    omega
  rw [Nat.cast_sub ha]
  have hprod :
      PrimeDivisor.ratioInv (PrimeDivisor.before S (descending S i)) =
        ∏ j ∈ (univ.filter (fun j : Fin S.card => i < j)),
          (1 - 1 / ((axes S j+1 : ℕ) : ℝ)) := by
    rw [PrimeDivisor.ratioInv,before_eq_image S i,prod_image (descending_injective S).injOn]
    apply prod_congr rfl
    intro j _
    rw [axes_succ S hS,one_div]
  rwa [hprod] at hg

theorem choice_pos (hS : PrimeDivisor.legal S) (c : Fin 2) :
    0 < Nat.card (RectangleBasis.Choice (axes S) (block S c)) := by
  rw [RectangleBasis.card_choices]
  apply prod_pos
  intro u _
  have hb := block_lt S hS c u.1
  unfold RectangleBasis.menu
  split
  · rw [card_compl,Fintype.card_fin]
    exact Nat.sub_pos_of_lt hb
  · simp

theorem partition (hS : PrimeDivisor.legal S) (hN : S.Nonempty) :
    ∃ χ : Digits (axes S) → Fin 2,
      (∀ i, ∀ t ∈ rectangle S i, χ t = i) ∧
      ∀ i, LinearIndepOn ℚ (PrimeCycle.value (axes S)) {t | χ t = i} := by
  apply RectangleBasis.partition_reserve (axes S) (block S)
    (axes_prime S hS) (axes_coprime S hS) (rectangle_disjoint S hN) (choice_pos S hS)
  intro i t ht
  exact RectangleBasis.retention_of_first_exit (axes S) (block S i) t
    (block_lt S hS i) ht (survival S hS i)

def available (c : Fin 2) (j : BasisDigits (axes S)) (i : Fin S.card) :
    Finset (Fin (axes S i+1)) :=
  univ.filter (fun s =>
    (j i).castSucc-s ∈ block S c i ∧ (j i).succ-s ∈ block S c i)

def hit (req : Fin 2 × BasisDigits (axes S)) (s : Digits (axes S)) : Prop :=
  ∀ i, s i ∈ available S req.1 req.2 i

local instance (req : Fin 2 × BasisDigits (axes S)) : DecidablePred (hit S req) :=
  fun _ => Classical.propDecidable _

theorem available_lower (hS : PrimeDivisor.legal S) (c : Fin 2)
    (j : BasisDigits (axes S)) (i : Fin S.card) :
    axes S i+1 ≤ 24*(available S c j i).card := by
  have ha : 0 < size S i := by
    have h2 : 2 ≤ size S i := le_max_left _ _
    omega
  have hcard : size S i-1 ≤ (available S c j i).card :=
    ShiftCover.local_coverage ha (interval_valid S hS c i) (j i)
  exact (size_bounds S hS i).2.trans (Nat.mul_le_mul_left _ hcard)

theorem hit_card (req : Fin 2 × BasisDigits (axes S)) :
    (univ.filter (hit S req)).card = ∏ i, (available S req.1 req.2 i).card := by
  classical
  let e : ↥(univ.filter (hit S req)) ≃ ((i : Fin S.card) → ↥(available S req.1 req.2 i)) := {
    toFun := fun (x : ↥(univ.filter (hit S req))) i => ⟨x.val i, (mem_filter.mp x.property).2 i⟩
    invFun := fun x => ⟨fun i => (x i).val, mem_filter.mpr ⟨mem_univ _,fun i => (x i).property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_pi] at h
  simpa only [Fintype.card_coe] using h

theorem hit_share (hS : PrimeDivisor.legal S) (req : Fin 2 × BasisDigits (axes S)) :
    ((24 : ℝ)^S.card)⁻¹ * Fintype.card (Digits (axes S)) ≤
      ((univ.filter (hit S req)).card : ℝ) := by
  have hcard : Fintype.card (Digits (axes S)) ≤
      24^S.card * (univ.filter (hit S req)).card := by
    rw [hit_card S]
    change Fintype.card (∀ i : Fin S.card, Fin (axes S i+1)) ≤ _
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∏ i, 24 * (available S req.1 req.2 i).card :=
        Finset.prod_le_prod (fun i _ => available_lower S hS req.1 req.2 i)
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hcast : (Fintype.card (Digits (axes S)) : ℝ) ≤
      24^S.card * ((univ.filter (hit S req)).card : ℝ) := by exact_mod_cast hcard
  have h24 : 0 < (24:ℝ)^S.card := by positivity
  rw [mul_comm,← div_eq_mul_inv]
  exact (div_le_iff₀ h24).mpr (by simpa only [mul_comm] using hcast)

theorem requirements_le (hS : PrimeDivisor.legal S) :
    Fintype.card (Fin 2 × BasisDigits (axes S)) ≤ 2 * PrimeDivisor.modulus S := by
  rw [← order_eq_modulus S hS,Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  change Fintype.card (∀ i : Fin S.card, Fin (axes S i)) ≤ _
  rw [Fintype.card_pi,CyclotomicRank.order]
  simp only [Fintype.card_fin]
  exact Finset.prod_le_prod fun i _ => Nat.le_succ _

theorem cover_budget (hS : PrimeDivisor.legal S) :
    exp (-(PrimeDivisor.labels S : ℝ)*((24 : ℝ)^S.card)⁻¹) *
      (Fintype.card (Fin 2 × BasisDigits (axes S)) : ℝ) < 1 := by
  classical
  let q := ((24 : ℝ)^S.card)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by unfold q; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hm : 0 < PrimeDivisor.modulus S := by
    unfold PrimeDivisor.modulus
    exact prod_pos fun p hp => (hS p hp).1.pos
  have hm' : (0 : ℝ) < PrimeDivisor.modulus S := by exact_mod_cast hm
  have hCeil := Nat.le_ceil ((24 : ℝ)^S.card * log (4*(PrimeDivisor.modulus S:ℝ)))
  have hc : log (4*(PrimeDivisor.modulus S:ℝ)) ≤ (PrimeDivisor.labels S:ℝ)*q := by
    unfold q PrimeDivisor.labels
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hCeil)
  have hExp : exp (-(PrimeDivisor.labels S : ℝ)*q) ≤ (4*(PrimeDivisor.modulus S:ℝ))⁻¹ := by
    rw [← exp_log (by positivity : 0 < 4*(PrimeDivisor.modulus S:ℝ)),← exp_neg]
    exact exp_le_exp.mpr (by linarith)
  have hU : (Fintype.card (Fin 2 × BasisDigits (axes S)) : ℝ) ≤ 2*(PrimeDivisor.modulus S:ℝ) := by
    exact_mod_cast requirements_le S hS
  have hR : exp (-(PrimeDivisor.labels S : ℝ)*q) * (Fintype.card (Fin 2 × BasisDigits (axes S)) : ℝ) < 1 := by
    calc
      _ ≤ (4*(PrimeDivisor.modulus S:ℝ))⁻¹ * (2*(PrimeDivisor.modulus S:ℝ)) :=
        mul_le_mul hExp hU (by positivity) (by positivity)
      _ = (1/2:ℝ) := by field_simp; norm_num
      _ < _ := by norm_num
  exact hR

theorem find_shifts (hS : PrimeDivisor.legal S) :
    ∃ shift : Fin (PrimeDivisor.labels S) → Digits (axes S),
      ∀ req : Fin 2 × BasisDigits (axes S), ∃ s : Fin (PrimeDivisor.labels S), hit S req (shift s) := by
  classical
  let q : ℝ := ((24 : ℝ)^S.card)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by unfold q; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let U : Finset (Fin 2 × BasisDigits (axes S)) := univ
  have _ : Nonempty (Digits (axes S)) := ⟨fun i => 0⟩
  have hR : exp (-(PrimeDivisor.labels S : ℝ)*q) * (U.card : ℝ) < 1 := by
    simpa only [q,U,card_univ] using cover_budget S hS
  have hc (p : Fin 2 × BasisDigits (axes S)) (_ : p ∈ U) :
      q * Fintype.card (Digits (axes S)) ≤ ((univ.filter (hit S p)).card : ℝ) :=
    hit_share S hS p
  obtain ⟨s,hs⟩ := ShiftCover.cover (I := Fin 2 × BasisDigits (axes S))
    (T := Digits (axes S)) (hit S) U q hq.le hq1 hc (PrimeDivisor.labels S) hR
  exact ⟨s,fun p => hs p (mem_univ p)⟩

theorem hit_box (req : Fin 2 × BasisDigits (axes S)) {s : Digits (axes S)}
    (h : hit S req s) {t : Digits (axes S)} (ht : t ∈ AdjacentTests.box (axes S) req.2) :
    t-s ∈ rectangle S req.1 := by
  intro i
  have ht' : ∀ p, t p = (req.2 p).succ ∨ t p = (req.2 p).castSucc := by
    simpa only [AdjacentTests.box,mem_filter,mem_univ,true_and] using ht
  have hi : (req.2 i).castSucc - s i ∈ block S req.1 i ∧
      (req.2 i).succ - s i ∈ block S req.1 i := (mem_filter.mp (h i)).2
  change t i - s i ∈ block S req.1 i
  rcases ht' i with hh | hh
  · rw [hh]; exact hi.2
  · rw [hh]; exact hi.1

theorem shifts (hS : PrimeDivisor.legal S) :
    ∃ shift : Fin (PrimeDivisor.labels S) → Digits (axes S),
      ∀ i (j : BasisDigits (axes S)), ∃ s : Fin (PrimeDivisor.labels S),
        ∀ t ∈ AdjacentTests.box (axes S) j, t-shift s ∈ rectangle S i := by
  obtain ⟨shift,hs⟩ := find_shifts S hS
  refine ⟨shift,fun c j => ?_⟩
  obtain ⟨k,hk⟩ := hs (c,j)
  exact ⟨k,fun _ ht => hit_box S (c,j) hk ht⟩

/-- Outputs the reserved class, independence, and shifted-box hypotheses of
ActualTransfer.transfer, with the exact palette of shift labels. -/
theorem data (hS : PrimeDivisor.legal S) (hN : S.Nonempty) :
    ∃ (base : Digits (axes S) → Fin 2)
      (shift : Fin (PrimeDivisor.labels S) → Digits (axes S)),
      (∀ i, ∀ t ∈ rectangle S i, base t=i) ∧
      (∀ i, LinearIndepOn ℚ (PrimeCycle.value (axes S)) {t | base t=i}) ∧
      (∀ i (j : BasisDigits (axes S)), ∃ s : Fin (PrimeDivisor.labels S),
        ∀ t ∈ AdjacentTests.box (axes S) j, t-shift s ∈ rectangle S i) := by
  obtain ⟨base,hrect,hind⟩ := partition S hS hN
  obtain ⟨shift,hbox⟩ := shifts S hS
  exact ⟨base,shift,hrect,hind,hbox⟩

end
end Unity.ActualRectangles
