module

public import UnityRelations.RoughExceptionsCost
public import UnityRelations.RoughExceptionsPool

/-!
# Counting the exceptional multiset in the large prime reduction

The cost of the low prime component is absorbed by the rank defect
at the second cutoff. We use the concrete threshold N ≥ 2.
-/

@[expose] public section
noncomputable section
namespace Unity.RoughExceptions
open Unity.RoughConnected Filter
open scoped Classical

/-- Every projected occurrence has at most d possible lifts. The
exceptional multiset may have any length below the prescribed bound. -/
theorem count {N n d : ℕ} {S₀ : Finset ℂ} {F : Finset (Multiset ℂ)}
    (hN : 2 ≤ N) (_hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hlog : Real.log (d : ℝ) ≤ Real.log 4 * Real.log (4*(N : ℝ))^4)
    (hs : S₀.card ≤ N)
    (hf : ∀ E ∈ F, (E.card : ℝ) ≤ delta N * N ∧
      ∀ z ∈ E, z^(n*d) = 1 ∧ proj n d z ∈ S₀) :
    (F.card : ℝ) ≤ Real.exp 16 ^ N := by
  let k := ⌊delta N * N⌋₊
  have hk : (k : ℝ) ≤ delta N * N :=
    Nat.floor_le (mul_nonneg (delta_nonneg hN) (Nat.cast_nonneg _))
  have h := count_nat (k := k) hd hc hs (F := F)
    (fun E hE => ⟨Nat.le_floor (hf E hE).1,(hf E hE).2⟩)
  exact le_trans (by exact_mod_cast h : (F.card : ℝ) ≤ ((N : ℝ)*d+1)^k)
    (word_bound hN hd hlog hk)

theorem uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (n d : ℕ) (S₀ : Finset ℂ)
      (F : Finset (Multiset ℂ)), 0 < n → 0 < d → n.Coprime d →
      Real.log (d : ℝ) ≤ Real.log 4 * Real.log (4*(N : ℝ))^4 → S₀.card ≤ N →
      (∀ E ∈ F, (E.card : ℝ) ≤ delta N * N ∧
        ∀ z ∈ E, z^(n*d) = 1 ∧ proj n d z ∈ S₀) → (F.card : ℝ) ≤ C ^ N := by
  refine ⟨Real.exp 16,Real.one_le_exp_iff.mpr (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  intro n d S₀ F hn hd hc hlog hs hf
  exact count hN hn hd hc hlog hs hf

end Unity.RoughExceptions
end
