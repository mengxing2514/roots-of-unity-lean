module

public import UnityRelations.ProbeMapTensor
public import UnityRelations.ProbeMapAmplify
import Mathlib.Tactic.Ring

/-!
# Bounded integer probes for low roots

An absolute success probability follows by taking just over d / φ(d)
independent repetitions and adding the sparse coordinates with signs.
The conductor calculation leaves the high roots as coefficients. The
same experiment works for every sublist of a given sum.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Unity.WeightedField Unity.FieldAxes Finset
open scoped Classical

variable {d q : ℕ} {Ω I Γ ι : Type}

private theorem abs_sum [Fintype I] (a : I → ℤ) :
    (∑ i, a i).natAbs ≤ ∑ i, (a i).natAbs := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_sum]
  simp only [Int.natCast_natAbs]
  exact Finset.abs_sum_le_sum_abs _ _

def scalar [Fintype I] (T : Ω → ℂ → I → ℤ) (pick : Γ → Fin q → Ω)
    (coin : Γ → Fin q → I → ℤ) (g : Γ) (z : ℂ) : ℤ :=
  ∑ b, ∑ i, coin g b i * T (pick g b) z i

theorem scalar_bound [Fintype Ω] [Fintype I] {T : Ω → ℂ → I → ℤ} (hT : Sparse d T)
    (pick : Γ → Fin q → Ω) {coin : Γ → Fin q → I → ℤ}
    (hcoin : ∀ g b i, (coin g b i).natAbs ≤ 1) (g : Γ) (z : ℂ) (hz : z ^ d = 1) :
    (scalar T pick coin g z).natAbs ≤ q := by
  unfold scalar
  refine (abs_sum _).trans ?_
  calc
    _ ≤ ∑ _ : Fin q, 1 := by
      refine Finset.sum_le_sum fun b _ => (abs_sum _).trans ?_
      refine le_trans ?_ (hT.size (pick g b) z hz)
      apply Finset.sum_le_sum
      intro i _
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul_right _ (hcoin g b i)).trans_eq (one_mul _)
    _ = q := by simp

theorem scalar_apply [Fintype I] [Fintype ι] (T : Ω → ℂ → I → ℤ)
    (pick : Γ → Fin q → Ω) (coin : Γ → Fin q → I → ℤ) (g : Γ) (a y : ι → ℂ) :
    (∑ i, a i * (scalar T pick coin g (y i) : ℂ)) =
      ∑ b, ∑ j, (coin g b j : ℂ) * ∑ i, a i * (T (pick g b) (y i) j : ℂ) := by
  simp only [scalar, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem repeats (hd : 0 < d) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 3 * (d : ℝ) / d.totient ∧ d ≤ q * d.totient := by
  have ht := Nat.totient_pos.mpr hd
  refine ⟨d / d.totient + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · rw [le_div_iff₀ (by exact_mod_cast ht : 0 < (d.totient : ℝ))]
    have h : (d / d.totient + 1) * d.totient ≤ 3 * d := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self d d.totient
      have := Nat.totient_le d
      omega
    exact_mod_cast h
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (d / d.totient)]
    have := Nat.div_add_mod d d.totient
    have := Nat.mod_lt d ht
    omega

/-- A finite uniform law on probes, with a fixed success fraction and a
bound on the absolute value at every low root. -/
theorem exists_probe (hsq : Squarefree d) : Probe d := by
  have hd : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨q, hq, hcost, hnq⟩ := repeats hd
  obtain ⟨Ω, I, fΩ, fI, hΩ, T, hT⟩ := sparse_exists hsq
  obtain ⟨Γ, fΓ, hΓ, pick, coin, hcoin, hs⟩ :=
    amplify (Ω := Ω) (I := I) hd (Nat.totient_pos.mpr hd) hnq
  refine ⟨q, hq, hcost, Γ, fΓ, hΓ, scalar T pick coin, scalar_bound hT pick hcoin, ?_⟩
  intro n hn hc ι _ x y c hx hy
  let E := K (⊥ : IntermediateField ℚ ℂ) n
  have hf : Fresh E d := fresh_conductor (E := ⊥) hn hd hc (inf_le_left.trans bot_le)
  let a := fun i => (c i : ℂ) * x i
  have ha (i) : a i ∈ E := E.mul_mem (E.intCast_mem _) (F_le_K _ _ (mem_F (hx i)))
  have ht := hT.test hf a y ha hy
  have he : (∑ i, a i * y i) = ∑ i, (c i : ℂ) * (x i * y i) := by
    simp only [a, mul_assoc]
  let A := fun ω j => ∑ i, a i * (T ω (y i) j : ℂ)
  have heval (g) :
      (∑ i, (c i : ℂ) * (x i * (scalar T pick coin g (y i) : ℂ))) =
        ∑ b, ∑ j, (coin g b j : ℂ) * A (pick g b) j := by
    refine Eq.trans ?_ (scalar_apply T pick coin g a y)
    simp only [a, mul_assoc]
  constructor
  · intro hz g
    have hv (ω j) : A ω j = 0 := ht.1 (he.trans hz) ω j
    simp only [heval, hv, mul_zero, sum_const_zero]
  · intro hnz
    have hlo := hs A (ht.2 (fun h => hnz (he.symm.trans h)))
    refine hlo.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro g hg
    exact Finset.mem_filter.mpr ⟨mem_univ _, by rw [heval]; exact (mem_filter.mp hg).2⟩

end Unity.ProbeMap
end
