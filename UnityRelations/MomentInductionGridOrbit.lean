module

public import UnityRelations.MomentInductionGridBasic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Independent row and column permutations preserve the equations,
the counting weight and the energy. -/

noncomputable section
namespace Unity.MomentInduction.MatrixSum
open Unity.HeavyRows Finset
open scoped Classical

variable {G : Type*} {q d : ℕ} {f : G → ℝ} {L U : ℝ}

def permute (σ τ : Equiv.Perm (Fin q)) (Z : Mat G q) : Mat G q :=
  fun i j => Z (σ i) (τ j)

def Invariant (S : Finset (Mat G q)) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin q), ∀ Z ∈ S, permute σ τ Z ∈ S

def orbit (T : Finset (Mat G q)) : Finset (Mat G q) :=
  univ.biUnion fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) => T.image (permute π.1 π.2)

theorem mem_orbit {Z : Mat G q} {T : Finset (Mat G q)} :
    Z ∈ orbit T ↔ ∃ σ τ : Equiv.Perm (Fin q), ∃ X ∈ T, permute σ τ X = Z := by
  simp only [orbit,mem_biUnion,mem_univ,true_and,mem_image,Prod.exists]

theorem subset_orbit (T : Finset (Mat G q)) : T ⊆ orbit T := by
  intro Z hZ
  exact mem_orbit.mpr ⟨Equiv.refl _,Equiv.refl _,Z,hZ,rfl⟩

theorem invariant_orbit (T : Finset (Mat G q)) : Invariant (orbit T) := by
  intro σ τ Z hZ
  obtain ⟨α,β,X,hX,rfl⟩ := mem_orbit.mp hZ
  exact mem_orbit.mpr ⟨σ.trans α,τ.trans β,X,hX,rfl⟩

theorem permute_weight (σ τ : Equiv.Perm (Fin q)) (f : G → ℝ) (Z : Mat G q) :
    weight f (permute σ τ Z) = weight f Z := by
  unfold weight permute
  refine Eq.trans ?_ (Equiv.prod_comp σ fun i => ∏ j, f (Z i j))
  exact prod_congr rfl fun i _ => Equiv.prod_comp τ fun j => f (Z (σ i) j)

theorem permute_cost (σ τ : Equiv.Perm (Fin q)) (f : G → ℝ) (Z : Mat G q) :
    cost f (permute σ τ Z) = cost f Z := by
  unfold cost permute
  refine Eq.trans ?_ (Equiv.sum_comp σ fun i => ∑ j, -Real.log (f (Z i j)))
  exact sum_congr rfl fun i _ => Equiv.sum_comp τ fun j => -Real.log (f (Z (σ i) j))

variable [AddCommGroup G]

theorem permute_rect (σ τ : Equiv.Perm (Fin q)) {Z : Mat G q} (h : Rect Z) :
    Rect (permute σ τ Z) := fun i j a b => h (σ i) (τ j) (σ a) (τ b)

/-- A bound for finite families stable under both permutation groups. -/
def FiniteBound (f : G → ℝ) (q : ℕ) (L U : ℝ) : Prop :=
  ∀ S : Finset (Mat G q), Invariant S → (∀ Z ∈ S, Rect Z) →
    (∀ Z ∈ S, (q : ℝ)^2 * (L/4) ≤ cost f Z) → ∑ Z ∈ S, weight f Z ≤ U

theorem FiniteBound.any_family (hb : FiniteBound f q L U) (hf : ∀ x, 0 < f x)
    (T : Finset (Mat G q)) (hr : ∀ Z ∈ T, Rect Z)
    (hc : ∀ Z ∈ T, (q : ℝ)^2 * (L/4) ≤ cost f Z) :
    ∑ Z ∈ T, weight f Z ≤ U := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_orbit T)
    (fun Z _ _ => (weight_pos hf Z).le)).trans (hb _ (invariant_orbit T) ?_ ?_)
  · intro Z hZ
    obtain ⟨σ,τ,X,hX,rfl⟩ := mem_orbit.mp hZ
    exact permute_rect σ τ (hr X hX)
  · intro Z hZ
    obtain ⟨σ,τ,X,hX,rfl⟩ := mem_orbit.mp hZ
    rw [permute_cost]
    exact hc X hX

end Unity.MomentInduction.MatrixSum
end
