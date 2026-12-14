module

public import UnityRelations.RoughProperBase
public import UnityRelations.RoughMiddleData
public import UnityRelations.RoughPrimeBounds
public import UnityRelations.RoughReference

@[expose] public section

namespace Unity.RoughStageTransport
open Finset Real CyclotomicBox BoundaryTransport RoughAxes RoughProperBase
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000

variable (R : Finset ℕ) (D A Q : ℝ)

theorem proper_for_localized (c : Digits (n R) → ℤ)
    (hc : RelationAxes.Minimal (n R) c) (hz : c 0 ≠ 0) :
    RoughMiddleData.Proper (Small R D A Q) (Mid R D A Q)
      (c ∘ grid R D A Q) ((0,0),0) := by
  intro w F hF hne
  apply actual_proper R D A Q c hc hz w F _ hne
  obtain ⟨x,hx,hocc⟩ := hF
  obtain ⟨a,ha⟩ := (RoughMiddleData.mem_occ _ _).mp hocc
  exact ⟨x,hx,a,ha⟩

theorem occupied_subset (c : Digits (n R) → ℤ) (C : Finset (Digits (n R)))
    (hC : ∀ a, c a ≠ 0 → a ∈ C) :
    RoughMiddleData.occupied (Small R D A Q) (Mid R D A Q) (c ∘ grid R D A Q) ⊆
      positions R D A Q C := by
  intro x hx
  exact covers_occupied R D A Q c C hC x.1 x.2 ((RoughMiddleData.mem_occ _ _).mp hx)

theorem support_grid_card (c : Digits (n R) → ℤ) :
    (RoughMiddleData.support (Small R D A Q) (Mid R D A Q) (c ∘ grid R D A Q)).card =
      (RelationAxes.support (n R) c).card := by
  classical
  let e := (grid R D A Q).toEmbedding
  have he : (RoughMiddleData.support (Small R D A Q) (Mid R D A Q)
      (c ∘ grid R D A Q)).map e = RelationAxes.support (n R) c := by
    ext x
    rw [Finset.mem_map,RelationAxes.mem_support]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (mem_filter.mp hz).2
    · intro hx
      let z := (grid R D A Q).symm x
      have hz : grid R D A Q z = x := (grid R D A Q).apply_symm_apply x
      exact ⟨z,mem_filter.mpr ⟨mem_univ _, fun h => hx (hz ▸ h)⟩,hz⟩
  exact (card_map _).symm.trans (congrArg Finset.card he)

variable {R D A Q}

private theorem prime_axis {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (p : P S) :
    n S p + 1 = p.val :=
  Nat.sub_add_cancel (hS p p.property).one_lt.le

theorem axisOrder {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    CyclotomicRank.order (n S) = ∏ p ∈ S,p := by
  unfold CyclotomicRank.order
  simp only [prime_axis hS]
  exact (Finset.prod_subtype S (fun _ => Iff.rfl) id).symm

theorem ref_mass_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    RoughReference.mass (n S) = ∑ p ∈ S, (p:ℝ)⁻¹ := by
  unfold RoughReference.mass
  simp only [prime_axis hS]
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) (fun p => (p:ℝ)⁻¹)).symm

theorem gram_euler {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (y : Digits (n S)) :
    ∑ x, CyclotomicGram.gram (n S) x y ^ 2 = Boundary.euler S := by
  rw [CyclotomicGram.sum_sq _ (fun p => by
    have := (hS p p.property).two_le
    dsimp [n]
    omega),Boundary.euler]
  calc
    _ = ∏ p : S, (1+((p.val:ℝ)-1)⁻¹) := prod_congr rfl fun p _ => by
      rw [show (n S p:ℝ) = (p.val:ℝ)-1 from by simpa only [n,Nat.cast_one] using (Nat.cast_sub (R := ℝ) (hS _ p.property).one_lt.le)]
    _ = ∏ p ∈ S, (1+((p:ℝ)-1)⁻¹) :=
      (Finset.prod_subtype S (fun _ => Iff.rfl) (fun p => 1+((p:ℝ)-1)⁻¹)).symm
    _ = _ := prod_congr rfl fun p hp => (Boundary.euler_factor (hS p hp)).symm

theorem reference_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Finset ℕ) (B K : ℝ), 1 ≤ B → 0 < K → 1 ≤ log K → (∀ p ∈ R, p.Prime) →
      RoughReference.mass (n (reference R (exp (B^2)) (exp (B^2)*K^10))) ≤ C*log K/B^2 := by
  obtain ⟨C,hC,hw⟩ := RoughPrimeBounds.reference_window
  refine ⟨10+C,by positivity,?_⟩
  intro R B K hB hK0 hK hR
  have hB0 : 0 < B := by linarith
  have hK1 : 1 ≤ K := by
    have h := exp_le_exp.mpr (show 0 ≤ log K by linarith)
    simpa [exp_log hK0] using h
  let A := exp (B^2)
  let Q := A*K^10
  have hA : 2 ≤ A := by
    unfold A
    have h := add_one_le_exp (B^2)
    nlinarith
  have hAQ : A ≤ Q := le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hK1)
  let T := reference R A Q
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ A < (p:ℝ) ∧ (p:ℝ) ≤ Q := by
    have h := reference_mem hp
    exact ⟨hR p h.1,h.2⟩
  have he := hw A Q T hA hAQ hT
  have hl : log Q - log A = 10*log K := by
    unfold Q
    rw [log_mul (exp_pos _).ne' (pow_pos hK0 _).ne',log_pow]
    push_cast
    ring
  rw [hl,show log A = B^2 from log_exp _] at he
  rw [ref_mass_eq (fun p hp => (hT p hp).1)]
  refine he.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  nlinarith [mul_nonneg hC (show 0 ≤ log K-1 by linarith)]

theorem middle_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Finset ℕ) (D B Q : ℝ), 1 ≤ B → (∀ p ∈ R, p.Prime) →
      ∀ y : Digits (n (middle R D (exp (B^2)) Q)),
        ∑ x, CyclotomicGram.gram (n (middle R D (exp (B^2)) Q)) x y ^ 2 ≤ C*B^2 := by
  obtain ⟨C,hC,hw⟩ := RoughPrimeBounds.gram_window
  refine ⟨C,hC,?_⟩
  intro R D B Q hB hR y
  have hA : 2 ≤ exp (B^2) := by nlinarith [add_one_le_exp (B^2)]
  let T := middle R D (exp (B^2)) Q
  have hT (p) (hp : p ∈ T) : p.Prime ∧ (p:ℝ) ≤ exp (B^2) := by
    have h := middle_mem hp
    exact ⟨hR p h.1,h.2.2⟩
  have he := hw (exp (B^2)) hA T hT
  rw [log_exp] at he
  rw [gram_euler (fun p hp => (hT p hp).1)]
  exact he

theorem small_order_bound {R : Finset ℕ} {A Q B Y : ℝ} (_hY : 0 ≤ Y)
    (hB : 0 ≤ B) (hR : ∀ p ∈ R, p.Prime ∧ Y < (p:ℝ)) :
    (CyclotomicRank.order (n (small R (max Y (B^(1/3:ℝ))) A Q)) : ℝ) ≤
      exp (log 4 * B^(1/3:ℝ)) := by
  let w := B^(1/3:ℝ)
  let T := small R (max Y w) A Q
  have hT (p) (hp : p ∈ T) : p.Prime ∧ (p:ℝ) ≤ w := by
    have hh := small_mem hp
    refine ⟨(hR p hh.1).1,?_⟩
    rcases le_total Y w with h | h
    · exact (max_eq_right h) ▸ hh.2
    · exact ((not_lt_of_ge ((max_eq_left h) ▸ hh.2)) (hR p hh.1).2).elim
  rw [axisOrder (fun p hp => (hT p hp).1)]
  exact RoughPrimeBounds.modulus_bound (rpow_nonneg hB _) hT

end
end Unity.RoughStageTransport
