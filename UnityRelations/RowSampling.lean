module

public import UnityRelations.RowSamplingAverage
public import UnityRelations.RowDegree
public import UnityRelations.RowSpace
public import UnityRelations.RowSpaceMulti

/-!
# Rational subspaces and rows of roots of unity

Enumerating each independent set in all orders cancels the factorial in
the degree estimate. The reduction to independent sets then covers
multisets with arbitrary rational coefficients.
-/

@[expose] public section
noncomputable section
namespace Unity.RowSampling
open Finset Module RowSpace
open scoped Classical

variable {m u : ℕ} {F : Finset (Finset ℂ)}

abbrev Enumerations (F : Finset (Finset ℂ)) (u : ℕ) :=
  (S : ↥F) × (Fin u ≃ ↥S.val)

def entries (x : Enumerations F u) (i : Fin u) : ℂ := (x.2 i).val

theorem entries_injective : Function.Injective (entries (F := F) (u := u)) := by
  rintro ⟨S, f⟩ ⟨T, g⟩ h
  have he (i) : (f i).val = (g i).val := congrFun h i
  have hst : S = T := by
    apply Subtype.ext
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := f.surjective ⟨z, hz⟩
      have hz' := (g i).property
      rwa [← he i, hi] at hz'
    · intro hz
      obtain ⟨i, hi⟩ := g.surjective ⟨z, hz⟩
      have hz' := (f i).property
      rwa [he i, hi] at hz'
  subst T
  have : f = g := Equiv.ext (fun i => Subtype.ext (he i))
  rw [this]

theorem enumerations_card (h : ∀ S ∈ F, S.card = u) :
    Fintype.card (Enumerations F u) = F.card * u.factorial := by
  unfold Enumerations
  rw [Fintype.card_sigma]
  have hh (S : ↥F) : Fintype.card (Fin u ≃ ↥S.val) = u.factorial := by
    let e := Fintype.equivOfCardEq (α := Fin u) (β := ↥S.val)
      (by rw [Fintype.card_fin, Fintype.card_coe, h S.val S.property])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  simp only [hh, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

theorem admissible_of_row {W : Submodule ℚ ℂ} (h : ∀ S ∈ F, IndependentRow m W S)
    (x : Enumerations F u) : Admissible m W (entries x) := by
  obtain ⟨hr, hi, c, hc, hm⟩ := h x.1.val x.1.property
  refine ⟨fun i => hr _ (x.2 i).property, hi.comp x.2 x.2.injective,
    fun i => c (entries x i), fun i => hc _ (x.2 i).property, ?_⟩
  have hs := x.2.sum_comp (fun z : ↥x.1.val => c z.val • z.val)
  have hs := hs.trans (sum_attach x.1.val (fun z => c z • z))
  simpa only [entries, Rat.smul_def] using (hs.symm ▸ hm :
    (∑ i, c (x.2 i).val • (x.2 i).val) ∈ W)

theorem one_le_ratio (m : ℕ) (hm : 0 < m) : 1 ≤ (m : ℝ) / m.totient := by
  have hp := Nat.totient_pos.mpr hm
  rw [one_le_div (by positivity : (0:ℝ) < m.totient)]
  exact_mod_cast Nat.totient_le m

/-- The independent set bound with an absolute constant. -/
theorem independent : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
    IndependentBound C m ((m : ℝ) / m.totient) := by
  obtain ⟨C, hC, hb⟩ := RowDegree.bound
  refine ⟨C, hC, ?_⟩
  intro m hm W _ u hu F hF
  let : NeZero m := ⟨hm.ne'⟩
  let ρ : ℝ := (m : ℝ) / m.totient
  let R := finrank ℚ W + u
  let T := ⌈Real.sqrt (ρ * (R : ℝ))⌉₊
  have hρ : 1 ≤ ρ := one_le_ratio m hm
  have hr : 0 < ρ * R := mul_pos (lt_of_lt_of_le zero_lt_one hρ)
    (Nat.cast_pos.mpr (by unfold R; omega))
  have ht : 0 < T := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hr)
  have hl : ρ * R ≤ (T : ℝ)^2 := (Real.sq_sqrt hr.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2)
  have h₁ := ordered W (entries (F := F) (u := u))
    (admissible_of_row (m := m) (fun S h => (hF S h).2)) entries_injective hu T ht hl
  have h₂ := h₁.trans (hb (finrank ℚ W) u ρ hu hρ)
  rw [enumerations_card (fun S h => (hF S h).1), Nat.cast_mul,
    mul_comm (F.card : ℝ), mul_assoc] at h₂
  exact le_of_mul_le_mul_left h₂ (by exact_mod_cast Nat.factorial_pos u)

/-- Full row estimate, including repetitions and a variable rational witness. -/
theorem bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
    Bound C m ((m : ℝ) / m.totient) := by
  obtain ⟨C, hC, h⟩ := independent
  exact ⟨2*C^2, by nlinarith, fun m hm => (h m hm).bound hC (by positivity)⟩

end Unity.RowSampling
