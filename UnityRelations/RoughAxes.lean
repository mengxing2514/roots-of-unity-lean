module

public import UnityRelations.BoundaryTransport
public import UnityRelations.RelationAxes
public import UnityRelations.CyclotomicProduct

@[expose] public section

namespace Unity.RoughAxes

open Finset CyclotomicBox BoundaryTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000

/-- Split a finite list of labelled prime axes by a decidable test without
changing any axis's prime label. -/
def partition (R : Finset ℕ) (t : ℕ → Prop) [DecidablePred t] :
    P R ≃ P (R.filter t) ⊕ P (R.filter fun p => ¬ t p) where
  toFun p := if h : t p.val then .inl ⟨p.val,mem_filter.mpr ⟨p.property,h⟩⟩
    else .inr ⟨p.val,mem_filter.mpr ⟨p.property,h⟩⟩
  invFun
    | .inl p => ⟨p.val,(mem_filter.mp p.property).1⟩
    | .inr p => ⟨p.val,(mem_filter.mp p.property).1⟩
  left_inv p := by by_cases h : t p.val <;> simp [h]
  right_inv p := by
    rcases p with p | p
    · have h := (mem_filter.mp p.property).2
      simp [h]
    · have h := (mem_filter.mp p.property).2
      simp [h]

section Reindex
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (a : I → ℕ) (b : J → ℕ) (e : I ≃ J) (he : ∀ p, a p = b (e p))

def reindex : Digits a ≃ Digits b :=
  (Equiv.piCongrRight (fun p => finCongr (congrArg (·+1) (he p)))).trans
    (Equiv.piCongrLeft (fun p => Fin (b p+1)) e)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem reindex_val (z : Digits a) (p : I) :
    ((reindex a b e he z) (e p)).val = (z p).val := by
  simp [reindex, Equiv.piCongrLeft_apply_apply]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem reindex_zero : reindex a b e he 0 = 0 := by
  funext p
  obtain ⟨p,rfl⟩ := e.surjective p
  ext
  exact reindex_val a b e he 0 p

omit [DecidableEq I] [DecidableEq J] in
theorem value_reindex (z : Digits a) :
    PrimeCycle.value b (reindex a b e he z) = PrimeCycle.value a z := by
  unfold PrimeCycle.value
  rw [← Equiv.prod_comp e (fun p => PrimeCycle.phase b p ^ (reindex a b e he z p).val)]
  exact prod_congr rfl fun p _ => by
    rw [reindex_val, show PrimeCycle.phase b (e p) = PrimeCycle.phase a p by simp [PrimeCycle.phase, he p]]

theorem total_reindex (c : Digits b → ℤ) :
    PrimeCycle.total a (c ∘ reindex a b e he) = PrimeCycle.total b c := by
  unfold PrimeCycle.total
  rw [← Equiv.sum_comp (reindex a b e he) (fun p => (c p : ℂ)*PrimeCycle.value b p)]
  exact sum_congr rfl fun p _ => by rw [value_reindex]; rfl

theorem support_reindex (c : Digits b → ℤ) :
    (RelationAxes.support a (c ∘ reindex a b e he)).map (reindex a b e he).toEmbedding =
      RelationAxes.support b c := by
  classical
  ext t
  rw [Finset.mem_map,RelationAxes.mem_support]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (RelationAxes.mem_support a).mp hp
  · intro h
    let q := reindex a b e he
    refine ⟨q.symm t,(RelationAxes.mem_support a).mpr ?_,q.apply_symm_apply t⟩
    change c (q (q.symm t)) ≠ 0
    rwa [q.apply_symm_apply]

theorem minimal_reindex (c : Digits b → ℤ) (hc : RelationAxes.Minimal b c) :
    RelationAxes.Minimal a (c ∘ reindex a b e he) := by
  classical
  let q := reindex a b e he
  refine ⟨(total_reindex a b e he c).trans hc.1,?_,?_⟩
  · intro h
    apply hc.2.1
    funext y
    have ht := congrFun h (q.symm y)
    change c (q (q.symm y)) = 0 at ht
    rwa [q.apply_symm_apply] at ht
  · intro U hU
    let V : Set (Digits b) := q.symm ⁻¹' U
    have hm : RelationAxes.mask a (c ∘ q) U = RelationAxes.mask b c V ∘ q := by
      funext p
      simp [RelationAxes.mask,V,q]
    rw [show reindex a b e he = q from rfl,hm] at hU ⊢
    have h := (total_reindex a b e he (RelationAxes.mask b c V)).symm.trans hU
    rcases hc.2.2 V h with hz | heq
    · left
      rw [hz]
      rfl
    · exact Or.inr (congrArg (· ∘ q) heq)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem pullback_injective :
    Function.Injective (fun c : Digits b → ℤ => c ∘ reindex a b e he) :=
  fun f g h => funext fun z => by
    obtain ⟨y,rfl⟩ := (reindex a b e he).surjective z
    exact congrFun h y

theorem support_card_reindex (c : Digits b → ℤ) :
    (RelationAxes.support a (c ∘ reindex a b e he)).card =
      (RelationAxes.support b c).card := by
  have h := congrArg Finset.card (support_reindex a b e he c)
  rwa [card_map] at h


end Reindex

/-- The three tests split the prime axes into four actual finite subsets:
reference, high, small, and middle, in that order. -/
def reference (R : Finset ℕ) (A Q : ℝ) : Finset ℕ := R.filter fun p => A < (p:ℝ) ∧ (p:ℝ) ≤ Q
def nonReference (R : Finset ℕ) (A Q : ℝ) : Finset ℕ := R.filter fun p => ¬(A < (p:ℝ) ∧ (p:ℝ) ≤ Q)
def high (R : Finset ℕ) (A Q : ℝ) : Finset ℕ := (nonReference R A Q).filter (fun p => Q < (p:ℝ))
def low (R : Finset ℕ) (A Q : ℝ) : Finset ℕ := (nonReference R A Q).filter (fun p => ¬ Q < (p:ℝ))
def small (R : Finset ℕ) (D A Q : ℝ) : Finset ℕ := (low R A Q).filter (fun p => (p:ℝ) ≤ D)
def middle (R : Finset ℕ) (D A Q : ℝ) : Finset ℕ := (low R A Q).filter (fun p => ¬ (p:ℝ) ≤ D)

abbrev Axes (R : Finset ℕ) (D A Q : ℝ) :=
  P (reference R A Q) ⊕ (P (high R A Q) ⊕ (P (small R D A Q) ⊕ P (middle R D A Q)))

def axes (R : Finset ℕ) (D A Q : ℝ) : Axes R D A Q → ℕ :=
  Sum.elim (n (reference R A Q)) (Sum.elim (n (high R A Q))
    (Sum.elim (n (small R D A Q)) (n (middle R D A Q))))

def axisEquiv (R : Finset ℕ) (D A Q : ℝ) : Axes R D A Q ≃ P R :=
  (show P R ≃ Axes R D A Q from calc
    P R ≃ P (reference R A Q) ⊕ P (nonReference R A Q) :=
      partition R (fun p => A < (p:ℝ) ∧ (p:ℝ) ≤ Q)
    _ ≃ P (reference R A Q) ⊕ (P (high R A Q) ⊕ P (low R A Q)) :=
      Equiv.sumCongr (Equiv.refl _) (partition (nonReference R A Q) (fun p => Q < (p:ℝ)))
    _ ≃ Axes R D A Q := Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) (partition (low R A Q) (fun p => (p:ℝ) ≤ D)))).symm

theorem axes_eq (R : Finset ℕ) (D A Q : ℝ) (p : Axes R D A Q) :
    axes R D A Q p = n R (axisEquiv R D A Q p) := by
  rcases p with p | p
  · rfl
  rcases p with p | (p | p) <;> rfl

def digits (R : Finset ℕ) (D A Q : ℝ) : Digits (axes R D A Q) ≃ Digits (n R) :=
  reindex _ _ _ (axes_eq R D A Q)

theorem reference_mem {R : Finset ℕ} {A Q : ℝ} {p : ℕ} (h : p ∈ reference R A Q) :
    p ∈ R ∧ A < (p:ℝ) ∧ (p:ℝ) ≤ Q := mem_filter.mp h

theorem high_mem {R : Finset ℕ} {A Q : ℝ} {p : ℕ} (h : p ∈ high R A Q) :
    p ∈ R ∧ Q < (p:ℝ) := ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem low_mem {R : Finset ℕ} {A Q : ℝ} {p : ℕ} (h : p ∈ low R A Q) :
    p ∈ R ∧ (p:ℝ) ≤ A := by
  have h₁ := mem_filter.mp (mem_filter.mp h).1
  exact ⟨h₁.1,not_lt.mp (fun hp => h₁.2 ⟨hp,not_lt.mp (mem_filter.mp h).2⟩)⟩

theorem small_mem {R : Finset ℕ} {D A Q : ℝ} {p : ℕ} (h : p ∈ small R D A Q) :
    p ∈ R ∧ (p:ℝ) ≤ D := ⟨(low_mem (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem middle_mem {R : Finset ℕ} {D A Q : ℝ} {p : ℕ} (h : p ∈ middle R D A Q) :
    p ∈ R ∧ D < (p:ℝ) ∧ (p:ℝ) ≤ A := by
  have h₁ := low_mem (mem_filter.mp h).1
  exact ⟨h₁.1,lt_of_not_ge (mem_filter.mp h).2,h₁.2⟩

theorem split_primes {R : Finset ℕ} (D A Q : ℝ) (hp : ∀ p ∈ R, Nat.Prime p) :
    ∀ p, (axes R D A Q p+1).Prime := by
  intro p
  rw [axes_eq]
  let v := axisEquiv R D A Q p
  have h := hp v v.property
  change (n R v + 1).Prime
  simpa only [n,Nat.sub_add_cancel h.one_lt.le] using h

theorem split_coprime {R : Finset ℕ} (D A Q : ℝ) (hp : ∀ p ∈ R, Nat.Prime p) :
    ∀ p q, p ≠ q → (axes R D A Q p+1).Coprime (axes R D A Q q+1) := by
  intro p q h
  rw [axes_eq,axes_eq]
  let e := axisEquiv R D A Q
  have h₁ := hp _ (e p).property
  have h₂ := hp _ (e q).property
  change (n R (e p)+1).Coprime (n R (e q)+1)
  rw [n,n,Nat.sub_add_cancel h₁.one_lt.le,Nat.sub_add_cancel h₂.one_lt.le]
  exact (Nat.coprime_primes h₁ h₂).mpr (fun h' => h (e.injective (Subtype.ext h')))

variable (R : Finset ℕ) (D A Q : ℝ)

abbrev RefDigits := Digits (n (reference R A Q))
abbrev HighDigits := Digits (n (high R A Q))
abbrev SmallDigits := Digits (n (small R D A Q))
abbrev MidDigits := Digits (n (middle R D A Q))

def splitDigits :
    (RefDigits R A Q × (HighDigits R A Q × (SmallDigits R D A Q × MidDigits R D A Q))) ≃
      Digits (axes R D A Q) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) (CyclotomicProduct.joined _ _)).trans
      (CyclotomicProduct.joined _ _))).trans (CyclotomicProduct.joined _ _)

def tupleDigits :
    (RefDigits R A Q × (HighDigits R A Q × (SmallDigits R D A Q × MidDigits R D A Q))) ≃
      Digits (n R) := (splitDigits R D A Q).trans (digits R D A Q)

theorem value_tuple
    (t : RefDigits R A Q × (HighDigits R A Q × (SmallDigits R D A Q × MidDigits R D A Q))) :
    PrimeCycle.value (n R) (tupleDigits R D A Q t) =
    PrimeCycle.value (n (reference R A Q)) t.1 *
      (PrimeCycle.value (n (high R A Q)) t.2.1 *
        (PrimeCycle.value (n (small R D A Q)) t.2.2.1 *
          PrimeCycle.value (n (middle R D A Q)) t.2.2.2)) := by
  change PrimeCycle.value (n R) (digits R D A Q (splitDigits R D A Q t)) = _
  rw [digits,value_reindex]
  change PrimeCycle.value (Sum.elim (n (reference R A Q)) _) (CyclotomicProduct.join _ _
    (t.1,CyclotomicProduct.join _ _ (t.2.1,CyclotomicProduct.join _ _ t.2.2))) = _
  rw [CyclotomicProduct.value_join,CyclotomicProduct.value_join,CyclotomicProduct.value_join]


end
end Unity.RoughAxes
