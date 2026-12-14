module

public import UnityRelations.CorrelationMoments
public import UnityRelations.CorrelationSubgroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Supermodularity at every positive integer moment

For subgroups A and B it suffices that the intersection be closed
under division by two. In particular this holds for lattice sections
of rational subspaces.
-/

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

theorem diag_saturated (hd : Doubles G) (D : AddSubgroup G)
    (hs : ∀ x : G, x + x ∈ D → x ∈ D) {r : ℕ} (hr : 0 < r) :
    ∀ x : Fin r → G, x + x ∈ D.map (diag G r) → x ∈ D.map (diag G r) := by
  intro x hx
  obtain ⟨z,hz,he⟩ := AddSubgroup.mem_map.mp hx
  let i : Fin r := ⟨0,hr⟩
  refine AddSubgroup.mem_map.mpr ⟨x i,hs _ ?_,?_⟩
  · have hi : z = x i + x i := congrFun he i
    exact hi ▸ hz
  · funext j
    exact hd ((congrFun he i).symm.trans (congrFun he j))

theorem mass_super (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) (A B : AddSubgroup G) (hs : ∀ x : G, x + x ∈ A ⊓ B → x ∈ A ⊓ B)
    {r : ℕ} (hr : 0 < r) :
    mass (fun x => f a t x ^ r) A * mass (fun x => f a t x ^ r) B ≤
      mass (fun x => f a t x ^ r) (A ⊔ B) * mass (fun x => f a t x ^ r) (A ⊓ B) := by
  have e := AddSubgroup.map_inf A B (diag G r) (diag_injective G hr)
  have hsat := diag_saturated hd (A ⊓ B) hs hr
  rw [e] at hsat
  have h := mass_super_F (tensorA (Fin r) a) (t := tensorT (Fin r) t)
    (fun z => ht z.2) (fun z => hlt z.2) (A.map (diag G r)) (B.map (diag G r)) hsat
  rw [← e, ← AddSubgroup.map_sup, mass_diag a ht hlt A hr, mass_diag a ht hlt B hr,
      mass_diag a ht hlt (A ⊔ B) hr, mass_diag a ht hlt (A ⊓ B) hr] at h
  rw [mass_pow_f, mass_pow_f, mass_pow_f, mass_pow_f, div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right h (mul_self_nonneg _)

theorem one_le_mass (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (A : AddSubgroup G) {r : ℕ} (hr : 0 < r) : 1 ≤ mass (fun x => f a t x ^ r) A := by
  have hs := (summable_pow_f a ht hlt hr).subtype (fun x => x ∈ A)
  have h := hs.le_tsum (0 : A) (fun z _ => pow_nonneg (f_nonneg a ht z) _)
  simpa [mass, f_zero a ht hlt] using h

/-- Equation (m:super) for the logarithmic partition functions. -/
theorem log_mass_super (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) (A B : AddSubgroup G) (hs : ∀ x : G, x + x ∈ A ⊓ B → x ∈ A ⊓ B)
    {r : ℕ} (hr : 0 < r) :
    Real.log (mass (fun x => f a t x ^ r) A) + Real.log (mass (fun x => f a t x ^ r) B) ≤
      Real.log (mass (fun x => f a t x ^ r) (A ⊔ B)) +
      Real.log (mass (fun x => f a t x ^ r) (A ⊓ B)) := by
  have hp (D : AddSubgroup G) := lt_of_lt_of_le zero_lt_one (one_le_mass a ht hlt D hr)
  rw [← Real.log_mul (hp A).ne' (hp B).ne', ← Real.log_mul (hp (A ⊔ B)).ne' (hp (A ⊓ B)).ne']
  exact Real.log_le_log (mul_pos (hp A) (hp B)) (mass_super a ht hlt hd A B hs hr)

end Unity.Correlation
end
