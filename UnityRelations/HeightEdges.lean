module

public import UnityRelations.HeightEdgesBlock
public import UnityRelations.HeightEdgesCount
public import UnityRelations.HeightPacking

@[expose] public section

/-!
# Many distinct supports for one common length

The colouring step supplies a degree greater than A^(j-1). Mann's
bound and the primorial estimate give A ≤ 4^j. This pays for the two
extra powers needed to give a common base for blocks of length j+1.
-/

noncomputable section
namespace Unity.HeightEdges
open Finset
open scoped Classical

variable {m y j A : ℕ}

theorem support_family (hm : 0 < m) (T : Third m) (y j : ℕ) :
    ∃ F : Finset (Finset ℂ), (∀ S ∈ F, Block m (y+1) (j+1) S) ∧
      F.card = (incident m y j 1).card := by
  let g (e : Finset ℂ) := T.support (e.erase 1)
  refine ⟨(incident m y j 1).image g,?_,card_image_of_injOn ?_⟩
  · intro S hS
    obtain ⟨e,he,rfl⟩ := mem_image.mp hS
    obtain ⟨h,ho,hj⟩ := (mem_incident hm).mp he
    rw [← hj]
    exact T.block hm h ho
  · intro e he f hf heq
    obtain ⟨h,ho,_⟩ := (mem_incident hm).mp he
    obtain ⟨h',ho',_⟩ := (mem_incident hm).mp hf
    have hdel : e.erase 1 = f.erase 1 := T.support_injective
      (fun x hx => h.2.1 x (mem_erase.mp hx).2)
      (fun x hx => h'.2.1 x (mem_erase.mp hx).2) heq
    exact (insert_erase ho).symm.trans ((congrArg (insert (1 : ℂ)) hdel).trans (insert_erase ho'))

theorem absorb_two (hm : 0 < m) (hj : 2 ≤ j)
    (h : A^(j-1) < (incident m y j 1).card) :
    ((A : ℝ)/16)^(j+1) ≤ (incident m y j 1).card := by
  have hA : A ≤ 4^j := by
    by_contra! hbig
    exact h.not_ge ((incident_upper hm y j).trans (Nat.pow_le_pow_left hbig.le _))
  have hs : A^2 ≤ 16^(j+1) := by
    have hh := Nat.pow_le_pow_left hA 2
    rw [← pow_mul,Nat.mul_comm j 2,pow_mul] at hh
    exact hh.trans (Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.le_succ j))
  have hprod : A^(j+1) ≤ (incident m y j 1).card * 16^(j+1) := by
    have he : A^(j+1) = A^(j-1) * A^2 := by rw [← pow_add,show j-1+2 = j+1 by omega]
    exact he.le.trans (Nat.mul_le_mul h.le hs)
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast hprod

/-- An explicit absolute constant for bounded integer coefficients.
The two-term construction includes m = 1. -/
theorem many_blocks_explicit (m y : ℕ) (hm : 0 < m) (hs : Squarefree m) (h3 : ¬3 ∣ m)
    (hy : 2 ≤ y) (hp : ∀ p ∈ m.primeFactors, p ≤ y) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ m+1 ∧ ∃ F : Finset (Finset ℂ),
      (∀ S ∈ F, Block m (y+1) d S) ∧
      ((1/8192 : ℝ) * m / m.totient)^d ≤ (F.card : ℝ) := by
  obtain ⟨T⟩ := third_exists hm h3
  have hφ := Nat.totient_pos.mpr hm
  have hφ' : (0 : ℝ) < m.totient := by exact_mod_cast hφ
  let A := m / (256 * m.totient)
  have hlo : m < 256 * m.totient * (A+1) :=
    Nat.lt_mul_div_succ m (by positivity)
  by_cases hzero : A = 0
  · refine ⟨2,le_rfl,by omega,{{T.w,T.v}},?_,?_⟩
    · intro S hS
      rw [mem_singleton.mp hS]
      exact T.pair hm y
    · rw [card_singleton,Nat.cast_one]
      rw [hzero,zero_add,mul_one] at hlo
      have hbound : (m : ℝ) < 256 * m.totient := by exact_mod_cast hlo
      apply pow_le_one₀ (by positivity)
      exact (div_le_iff₀ hφ').mpr (by linarith only [hbound,hφ'])
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr hzero
  have hgap : 4*A*(32*m.totient) < m := by
    have hub : 256 * m.totient * A ≤ m := Nat.mul_div_le m _
    have hpos : 0 < m.totient * A := Nat.mul_pos hφ hA
    nlinarith only [hub,hpos]
  obtain ⟨j,hj,hjm,hcnt⟩ := many_incident hm hA hgap (HeightPacking.card_le m y hs hy hp)
  obtain ⟨F,hF,hcard⟩ := support_family hm T y j
  refine ⟨j+1,by omega,by omega,F,hF,?_⟩
  rw [hcard]
  refine le_trans ?_ (absorb_two hm hj hcnt)
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_iff₀ hφ').mpr
  have hu : m ≤ 512*A*m.totient := by
    have hmul := Nat.mul_le_mul_left (256*m.totient) (show A+1 ≤ 2*A by omega)
    nlinarith only [hlo,hmul]
  have hu' : (m : ℝ) ≤ 512*A*m.totient := by exact_mod_cast hu
  linarith only [hu']

theorem many_blocks :
    ∃ c : ℝ, 0 < c ∧ ∀ m y : ℕ, 0 < m → Squarefree m → ¬3 ∣ m → 2 ≤ y →
      (∀ p ∈ m.primeFactors, p ≤ y) →
      ∃ d : ℕ, 2 ≤ d ∧ d ≤ m+1 ∧ ∃ F : Finset (Finset ℂ),
        (∀ S ∈ F, Block m (y+1) d S) ∧ (c * m / m.totient)^d ≤ (F.card : ℝ) :=
  ⟨1/8192,by norm_num,many_blocks_explicit⟩

end Unity.HeightEdges
end
