module

public import UnityRelations.CorrelationMaximum
public import UnityRelations.CorrelationTensor
public import UnityRelations.CorrelationQuotient
public import UnityRelations.CorrelationPositive

/-!
# Positive integral moments and their cosets

Restrict r independent copies to the diagonal. Every translated subgroup
has mass at most that of the subgroup, for every positive moment.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

theorem summable_pow_f (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    {r : ℕ} (hr : 0 < r) : Summable (fun x => f a t x ^ r) := by
  refine Summable.of_nonneg_of_le (fun x => pow_nonneg (f_nonneg a ht x) r)
    (fun x => ?_) (summable_f a ht hlt)
  exact pow_le_of_le_one (f_nonneg a ht x) (f_le_one a ht hlt x) hr.ne'

/-- Embedding of the lattice into the diagonal of its r-th power. -/
def diag (G : Type*) [AddCommGroup G] (r : ℕ) : G →+ (Fin r → G) :=
  AddMonoidHom.pi fun _ => AddMonoidHom.id G

theorem diag_injective (G : Type*) [AddCommGroup G] {r : ℕ} (hr : 0 < r) :
    Function.Injective (diag G r) :=
  fun _ _ h => congrFun h ⟨0,hr⟩

theorem tensor_F_diag (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (r : ℕ) (x : G) :
    F (tensorA (Fin r) a) (tensorT (Fin r) t) (diag G r x) = F a t x ^ r := by
  rw [tensor_F a ht hlt]
  change (∏ _ : Fin r, F a t x) = F a t x ^ r
  rw [prod_const,card_univ,Fintype.card_fin]

theorem shiftMass_diag (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) {r : ℕ} (hr : 0 < r) (y : G) :
    shiftMass (F (tensorA (Fin r) a) (tensorT (Fin r) t)) (A.map (diag G r))
      (diag G r y) = shiftMass (fun x => F a t x ^ r) A y := by
  let e := A.equivMapOfInjective (diag G r) (diag_injective G hr)
  unfold shiftMass
  rw [← e.toEquiv.tsum_eq]
  refine tsum_congr fun z => ?_
  change F (tensorA (Fin r) a) (tensorT (Fin r) t)
    (diag G r y + diag G r z.val) = F a t (y + z.val) ^ r
  rw [← map_add, tensor_F_diag a ht hlt]

theorem mass_diag (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) {r : ℕ} (hr : 0 < r) :
    mass (F (tensorA (Fin r) a) (tensorT (Fin r) t)) (A.map (diag G r)) =
      mass (fun x => F a t x ^ r) A := by
  simpa [shiftMass,mass] using shiftMass_diag a ht hlt A hr 0

theorem shiftMass_le_mass_F (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) (y : G) : shiftMass (F a t) A y ≤ mass (F a t) A := by
  rw [← F_quotient a ht hlt, ← F_quotient_zero a ht hlt]
  exact F_le_F_zero _ ht hlt _

theorem mass_pow_f (a : ι → G) (t : ι → ℝ) (A : AddSubgroup G) (r : ℕ) :
    mass (fun x => f a t x ^ r) A = mass (fun x => F a t x ^ r) A / F a t 0 ^ r := by
  simp only [mass,f,div_pow,tsum_div_const]

/-- The coset bound holds without any saturation requirement. -/
theorem shiftMass_le_mass (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) {r : ℕ} (hr : 0 < r) (y : G) :
    shiftMass (fun x => f a t x ^ r) A y ≤ mass (fun x => f a t x ^ r) A := by
  have h := shiftMass_le_mass_F (tensorA (Fin r) a) (t := tensorT (Fin r) t)
    (fun z => ht z.2) (fun z => hlt z.2) (A.map (diag G r)) (diag G r y)
  rw [shiftMass_diag a ht hlt A hr, mass_diag a ht hlt A hr] at h
  rw [mass_pow_f]
  simp only [shiftMass,f,div_pow,tsum_div_const]
  exact div_le_div_of_nonneg_right h (pow_nonneg (F_nonneg a ht 0) r)

end Unity.Correlation
end
