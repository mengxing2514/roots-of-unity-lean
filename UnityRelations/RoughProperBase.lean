module

public import UnityRelations.RoughAxes

@[expose] public section

/-! A nonempty subset of occupied positions within one row is a proper
subrelation if it avoids the root anchor. -/
namespace Unity.RoughProperBase

open Finset CyclotomicBox BoundaryTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

section General
variable {P S M W : Type*} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
  (g : P → ℕ) (s : S → ℕ) (m : M → ℕ)

abbrev Grid (W : Type*) (s : S → ℕ) (m : M → ℕ) := (W × Digits m) × Digits s

/-- Abstract over the four-way digit equivalence; the single required
identity is that value splits as a common row factor times the low value. -/
theorem low_total_nonzero (e : Grid W s m ≃ Digits g) (v : W → ℂ)
    (hvalue : ∀ w x a, PrimeCycle.value g (e ((w,x),a)) =
      v w * (PrimeCycle.value s a * PrimeCycle.value m x))
    (c : Digits g → ℤ) (hc : RelationAxes.Minimal g c)
    {oa : Grid W s m} (ho : c (e oa) ≠ 0)
    (w : W) (F : Finset (Digits m))
    (hF : ∃ x ∈ F, ∃ a, c (e ((w,x),a)) ≠ 0)
    (hne : w ≠ oa.1.1 ∨ oa.1.2 ∉ F) :
    PrimeCycle.total (Sum.elim s m)
      (CyclotomicProduct.split s m (fun a x => if x ∈ F then c (e ((w,x),a)) else 0)) ≠ 0 := by
  classical
  let U : Set (Digits g) := {z | (e.symm z).1.1 = w ∧ (e.symm z).1.2 ∈ F}
  let C := RelationAxes.mask g c U
  let d := fun a x => if x ∈ F then c (e ((w,x),a)) else 0
  have hmem (z : Grid W s m) : e z ∈ U ↔ z.1.1 = w ∧ z.1.2 ∈ F := by
    simp only [U,Set.mem_ofPred_eq,Equiv.symm_apply_apply]
  have hproper : C ≠ c := by
    intro h
    have hu : e oa ∉ U := by
      rw [hmem]
      exact fun he => hne.elim (fun h => h he.1.symm) (fun h => h he.2)
    have he := congrFun h (e oa)
    exact ho (by simpa [C,RelationAxes.mask,hu] using he.symm)
  have hnonempty : C ≠ 0 := by
    obtain ⟨x,hx,a,ha⟩ := hF
    intro h
    have he := congrFun h (e ((w,x),a))
    have hu : e ((w,x),a) ∈ U := (hmem _).mpr ⟨rfl,hx⟩
    exact ha (by simpa [C,RelationAxes.mask,hu] using he)
  have heval (u : W) (x : Digits m) (a : Digits s) :
      (C (e ((u,x),a)) : ℂ) * PrimeCycle.value g (e ((u,x),a)) =
      if u = w then v w * ((d a x : ℂ) *
        (PrimeCycle.value s a * PrimeCycle.value m x)) else 0 := by
    by_cases hu : u = w
    · subst u
      by_cases hx : x ∈ F
      · have hzu := (hmem ((w,x),a)).mpr ⟨rfl,hx⟩
        simp [C,RelationAxes.mask,hzu,d,hx,hvalue,mul_left_comm]
      · have hzu : e ((w,x),a) ∉ U := by rw [hmem]; simp [hx]
        simp [C,RelationAxes.mask,hzu,d,hx]
    · have hzu : e ((u,x),a) ∉ U := by rw [hmem]; simp [hu]
      simp [C,RelationAxes.mask,hzu,hu]
  have hevalSum (u : W) :
      (∑ x : Digits m, ∑ a : Digits s,
        (C (e ((u,x),a)) : ℂ) * PrimeCycle.value g (e ((u,x),a))) =
      if u = w then v w * PrimeCycle.total (Sum.elim s m) (CyclotomicProduct.split s m d) else 0 := by
    by_cases hu : u = w
    · simp only [heval,hu,ite_true,CyclotomicProduct.total_split,mul_sum]
      rw [sum_comm]
    · simp [heval,hu]
  have htotal : PrimeCycle.total g C =
      v w * PrimeCycle.total (Sum.elim s m) (CyclotomicProduct.split s m d) := by
    rw [PrimeCycle.total,← Equiv.sum_comp e (fun p => (C p : ℂ)*PrimeCycle.value g p)]
    simp only [Fintype.sum_prod_type]
    simp only [hevalSum]
    simp
  intro hz
  apply (hc.2.2 U (by rw [show RelationAxes.mask g c U = C from rfl,htotal,hz,mul_zero])).elim
    hnonempty hproper

end General

section Actual
variable (R : Finset ℕ) (D A Q : ℝ)

open RoughAxes

abbrev Small := n (small R D A Q)
abbrev Mid := n (middle R D A Q)
abbrev Row := RefDigits R A Q × HighDigits R A Q

def grid : Grid (Row R A Q) (Small R D A Q) (Mid R D A Q) ≃ Digits (n R) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).trans (tupleDigits R D A Q)))

theorem grid_apply (w : Row R A Q) (x : MidDigits R D A Q) (a : SmallDigits R D A Q) :
    grid R D A Q ((w,x),a) = tupleDigits R D A Q (w.1,(w.2,(a,x))) := rfl

theorem value_grid (w : Row R A Q) (x : MidDigits R D A Q) (a : SmallDigits R D A Q) :
    PrimeCycle.value (n R) (grid R D A Q ((w,x),a)) =
      (PrimeCycle.value (n (reference R A Q)) w.1 * PrimeCycle.value (n (high R A Q)) w.2) *
      (PrimeCycle.value (Small R D A Q) a * PrimeCycle.value (Mid R D A Q) x) := by
  rw [grid_apply,value_tuple]
  exact (mul_assoc _ _ _).symm

def anchor : Grid (Row R A Q) (Small R D A Q) (Mid R D A Q) :=
  (((0,0),0),0)

theorem grid_anchor : grid R D A Q (anchor R D A Q) = 0 := by
  rw [anchor,grid_apply]
  change digits R D A Q (splitDigits R D A Q (0,(0,(0,0)))) = 0
  have he : splitDigits R D A Q (0,(0,(0,0))) = 0 := by
    funext p
    rcases p with p | (p | (p | p)) <;> rfl
  rw [he,digits,reindex_zero]

theorem actual_proper (c : Digits (n R) → ℤ)
    (hc : RelationAxes.Minimal (n R) c) (hz : c 0 ≠ 0) :
    ∀ (w : Row R A Q) (F : Finset (MidDigits R D A Q)),
      (∃ x ∈ F, ∃ a, c (grid R D A Q ((w,x),a)) ≠ 0) →
      (w ≠ (0,0) ∨ 0 ∉ F) →
      PrimeCycle.total (Sum.elim (Small R D A Q) (Mid R D A Q))
        (CyclotomicProduct.split (Small R D A Q) (Mid R D A Q)
          (fun a x => if x ∈ F then c (grid R D A Q ((w,x),a)) else 0)) ≠ 0 := by
  intro w F hF hne
  apply low_total_nonzero _ _ _ (grid R D A Q)
    (fun w => PrimeCycle.value (n (reference R A Q)) w.1 * PrimeCycle.value (n (high R A Q)) w.2)
    (value_grid R D A Q) c hc (oa := anchor R D A Q)
  · rwa [grid_anchor]
  · exact hF
  · exact hne

/-- Pull the ambient envelope back to tuple coordinates; its cardinality
is unchanged. -/
def envelope (C : Finset (Digits (n R))) :
    Finset (Grid (Row R A Q) (Small R D A Q) (Mid R D A Q)) :=
  C.map (grid R D A Q).symm.toEmbedding

@[simp] theorem envelope_card (C : Finset (Digits (n R))) :
    (envelope R D A Q C).card = C.card := card_map _

theorem mem_envelope (C : Finset (Digits (n R))) (z) :
    z ∈ envelope R D A Q C ↔ grid R D A Q z ∈ C := by
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hx
  · intro h
    exact mem_map.mpr ⟨grid R D A Q z,h,(grid R D A Q).symm_apply_apply z⟩

/-- Project the envelope to row + middle positions, forgetting small digits. -/
def positions (C : Finset (Digits (n R))) : Finset (Row R A Q × MidDigits R D A Q) := by
  classical
  exact (envelope R D A Q C).image Prod.fst

theorem positions_card (C : Finset (Digits (n R))) :
    (positions R D A Q C).card ≤ C.card := by
  unfold positions
  exact card_image_le.trans_eq (envelope_card R D A Q C)

theorem covers_occupied (c : Digits (n R) → ℤ) (C : Finset (Digits (n R)))
    (hC : ∀ a, c a ≠ 0 → a ∈ C) :
    ∀ w x, (∃ a, c (grid R D A Q ((w,x),a)) ≠ 0) → (w,x) ∈ positions R D A Q C := by
  rintro w x ⟨a,ha⟩
  exact mem_image.mpr ⟨((w,x),a),(mem_envelope R D A Q C _).mpr (hC _ ha),rfl⟩


end Actual
end
end Unity.RoughProperBase
