module

public import UnityRelations.RationalFibres
public import UnityRelations.RoughFamily

/-!
# The support on the first group of large primes

We use the homogeneous equation, retaining its term at 1 until after the
first projection. This gives one connected set even with repeated roots.
The remaining multiset is then counted with target 1.
-/

@[expose] public section
noncomputable section
namespace Unity.RationalProjection
open Unity.Variable Unity.RoughModuli Unity.RoughConnected Unity.VariableCounting
open Finset Real
open scoped Classical

variable {P : Set ℕ} {N k : ℕ} {C ρ : ℝ} {S : Finset ℂ}

def support (P : Set ℕ) {N : ℕ} (z : Fin N → ℂ) : Finset ℂ :=
  univ.image fun i => proj (a P N * b P N) (d P N) (z i)

theorem support_card (P : Set ℕ) (z : Fin N → ℂ) : (support P z).card ≤ N := by
  exact card_image_le.trans (by simp)

theorem support_data (hN : 1 ≤ N) {z : Fin N → ℂ} (hz : z ∈ Rational P N) :
    1 ∈ support P z ∧ Connected (support P z) ∧
      (∀ x ∈ support P z, x ^ (∏ p ∈ R P N, p) = 1) ∧ (support P z).card ≤ N := by
  have hr := RoughModuli.root hN hz
  obtain ⟨c, _, hm⟩ := hz.2.2
  obtain ⟨h1, hconn⟩ := RoughSupport.of_minimal (Nat.mul_pos (a_pos P N) (b_pos P N))
    (d_pos P N) (coprime_ab_d P N) hN hr hz.1 hm
  refine ⟨h1, hconn, ?_, support_card P z⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have hp := proj_pow (coprime_ab_d P N) (hr i)
  rw [ab_eq P hN] at hp
  rw [ab_eq P hN]
  exact hp

theorem supports (hN : 1 ≤ N) (hL : 16 ≤ L N) (F : Finset (Fin N → ℂ))
    (hf : ∀ z ∈ F, z ∈ Rational P N) :
    ((F.image (support P)).card : ℝ) ≤ exp 31 ^ N := by
  have hQ : R P N ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨R_le P N p hp, R_primes P N p hp⟩
  refine RoughFamily.card_bound_explicit hN hL (R P N) hQ (R_large P N) _ ?_
  intro S hS
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hS
  exact support_data hN (hf z hz)

theorem tail_above (hN : 1 ≤ k+1) {z : Fin (k+1) → ℂ}
    (hz : z ∈ Rational P (k+1)) (he : support P z = S) :
    RationalFibres.Above P (k+1) S (tail z) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  rw [← he]
  exact ⟨RoughModuli.root hN hz _, mem_image_of_mem _ (mem_univ i.castSucc)⟩

theorem same_support (hN : 2 ≤ k+1) (hY : 2 < Y (k+1)) (hs : S.card ≤ k+1)
    (h : RowSpace.Bound C (b P (k+1) * d P (k+1)) ρ) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (F : Finset (Fin (k+1) → ℂ)) (hf : ∀ z ∈ F, z ∈ Rational P (k+1))
    (he : ∀ z ∈ F, support P z = S) :
    (F.card : ℝ) ≤ k.factorial *
      (2^(k+1) * (exp 16 ^ (k+1) * (4^(k+1) * (C^(2*k+1) * ρ^k)))) := by
  have ho := ordered F (fun z hz => (hf z hz).1)
  have hu : (F.card : ℝ) ≤ (k.factorial : ℝ) * (F.image tail).card := by exact_mod_cast ho
  refine hu.trans (mul_le_mul_of_nonneg_left
    (RationalFibres.projected hN hY (Nat.le_succ _) hs h hC hρ _ ?_ ?_ ?_) (Nat.cast_nonneg _))
  · intro M hM
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hM
    exact tail_above (Nat.succ_pos _) (hf z hz) (he z hz)
  · intro M hM
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hM
    refine RoughRows.Valid.of_rational (hf z hz) ?_
    intro i
    rw [← Nat.mul_assoc]
    exact RoughModuli.root (Nat.succ_pos _) (hf z hz) i
  · intro M hM
    obtain ⟨z, _, rfl⟩ := mem_image.mp hM
    exact tail_card z

theorem count (hN : 2 ≤ k+1) (hL : 16 ≤ L (k+1))
    (h : RowSpace.Bound C (b P (k+1) * d P (k+1)) ρ) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (F : Finset (Fin (k+1) → ℂ)) (hf : ∀ z ∈ F, z ∈ Rational P (k+1)) :
    (F.card : ℝ) ≤ exp 31 ^ (k+1) * (k.factorial *
      (2^(k+1) * (exp 16 ^ (k+1) * (4^(k+1) * (C^(2*k+1) * ρ^k))))) := by
  have hc₀ := zero_le_one.trans hC
  have hr₀ := zero_le_one.trans hρ
  have hY : 2 < Y (k+1) := by
    exact (by norm_num : (2:ℝ) < 16^8).trans_le
      (pow_le_pow_left₀ (by norm_num) hL 8)
  refine RoughTree.fibres F (support P) (by positivity)
    (supports (Nat.succ_pos _) hL F hf) ?_
  intro S hS
  obtain ⟨z, _, rfl⟩ := mem_image.mp hS
  exact same_support hN hY (support_card P z) h hC hρ _
    (fun x hx => hf x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)

end Unity.RationalProjection
