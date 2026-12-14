module

public import UnityRelations.RoughSupport
public import UnityRelations.RoughFamilyParams

/-!
# Counting over all supports

For the bound at the ambient length we can list every subset of the
available primes. Grouping by this subset and by the cardinality costs
only an exponential factor in the length.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughFamily
open Finset Real Unity.RoughTree Unity.RoughConnected Unity.RoughSplit
open scoped Classical

variable {N : ℕ} {Q : Finset ℕ}

theorem prime_count (hQ : Q ⊆ Nat.primesLE N) : Q.card ≤ N + 1 := by
  have hs : Q ⊆ Finset.range (N + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (hQ hp)).1)
  exact (Finset.card_le_card hs).trans_eq (Finset.card_range _)

private theorem key_count (hn : 1 ≤ N) (hQ : Q ⊆ Nat.primesLE N) :
    ((Q.powerset.card * (Finset.range (N + 1)).card : ℕ) : ℝ) ≤ exp (3 * N) := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hc : (Q.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast prime_count hQ
  have ht : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ) ^ Q.card ≤ exp (Q.card : ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) ht Q.card
  rw [card_powerset, card_range]
  push_cast
  exact (mul_le_mul hpow (Real.add_one_le_exp _) (by positivity) (by positivity)).trans (by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hn', hc])

private theorem no_primes {F : Finset (Finset ℂ)} (hF : ∀ S ∈ F, Valid ∅ S) :
    (F.card : ℝ) ≤ exp (28 * N) := by
  have h : F.card ≤ 1 := Finset.card_le_one.mpr fun S hS T hT =>
    (RoughSupport.valid_empty (hF S hS)).trans (RoughSupport.valid_empty (hF T hT)).symm
  exact (show (F.card : ℝ) ≤ 1 by exact_mod_cast h).trans
    (Real.one_le_exp (by positivity))

theorem combine (hn : 1 ≤ N) (hQ : Q ⊆ Nat.primesLE N)
    (hc : ∀ P : Finset ℕ, P ⊆ Q → P.Nonempty → ∀ l : ℕ, l ≤ N →
      ∀ G : Finset (Finset ℂ), (∀ S ∈ G, Valid P S ∧ S.card = l) →
      (G.card : ℝ) ≤ exp (28 * N))
    (F : Finset (Finset ℂ))
    (hF : ∀ S ∈ F, 1 ∈ S ∧ Connected S ∧ (∀ z ∈ S, z ^ modulus Q = 1) ∧ S.card ≤ N) :
    (F.card : ℝ) ≤ exp 31 ^ N := by
  have hp : ∀ p ∈ Q, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp (hQ h)).2
  have hs (S) (h : S ∈ F) : ∃ P ⊆ Q, Valid P S :=
    RoughSupport.exists_valid hp (hF S h).1 (hF S h).2.1 (hF S h).2.2.1
  choose! support hsub hv using hs
  let f := fun S => (support S, S.card)
  have hm : ((F.image f).card : ℝ) ≤ exp (3 * N) := by
    have h : F.image f ⊆ Q.powerset ×ˢ Finset.range (N + 1) := by
      intro x hx
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_powerset.mpr (hsub S hS), mem_range.mpr
        (Nat.lt_succ_of_le (hF S hS).2.2.2)⟩
    have hc := Finset.card_le_card h
    rw [card_product] at hc
    exact le_trans (Nat.cast_le.mpr hc) (key_count hn hQ)
  have hx : exp (3 * (N : ℝ)) * exp (28 * N) = exp 31 ^ N := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hx]
  calc
    (F.card : ℝ) = ∑ b ∈ F.image f, ((F.filter fun S => f S = b).card : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
    _ ≤ ∑ _ ∈ F.image f, exp (28 * N) := Finset.sum_le_sum ?_
    _ = ((F.image f).card : ℝ) * exp (28 * N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  intro b hb
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hb
  let G := F.filter fun S => f S = f T
  have hvalid (S) (hS : S ∈ G) : Valid (support T) S ∧ S.card = T.card := by
    obtain ⟨hm, he⟩ := mem_filter.mp hS
    have heq : support S = support T := congrArg Prod.fst he
    exact ⟨heq ▸ hv S hm, congrArg Prod.snd he⟩
  rcases (support T).eq_empty_or_nonempty with h0 | h0
  · exact no_primes (N := N) (F := G) (fun S hS => h0 ▸ (hvalid S hS).1)
  · exact hc _ (hsub T hT) h0 _ (hF T hT).2.2.2 G hvalid

end Unity.RoughFamily
end
