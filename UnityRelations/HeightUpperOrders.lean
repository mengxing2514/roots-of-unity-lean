module

public import UnityRelations.HeightUpperMass

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

open Unity.HeightUpper.Rough Unity.MomentInsertion Unity.MergedAxes

/-- Inputs from the integer dimension theorem in the entropy estimate. -/
def Dimension : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G], EntropyGain.GGMT G

namespace Coarse

variable {m H n : ℕ}

theorem squarefree_mass (c : Choice) (hdim : Dimension) (hH : 1 ≤ H)
    (hm : 0 < m) (hs : Squarefree m)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → (6*c.K*H)^(c.s*c.d) ≤ p)
    (W : Finset (Word ℤ)) (hW : ∀ s ∈ W, Block m s) :
    (∑ s ∈ W, (rate c.K * Real.exp (-1)) ^ cost H s) ≤ 1 := by
  let B := m.primeFactorsList.reverse
  have he : B.prod = m := by unfold B; rw [List.prod_reverse, Nat.prod_primeFactorsList hm.ne']
  have hnd : B.Nodup := List.nodup_reverse.mpr ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hs)
  have hsort : B.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted m).pairwise
  have hpr (p : ℕ) (hp : p ∈ B) : p.Prime ∧ (6*c.K*H)^(c.s*c.d) ≤ p := by
    obtain ⟨hprime, hdiv⟩ := (Nat.mem_primeFactorsList hm.ne').mp (List.mem_reverse.mp hp)
    exact ⟨hprime, hrough p hprime hdiv⟩
  have hB := c.holds hH hnd hpr
  have hreg := c.regime hH hdim
  have ht := rate_pos (show 0 < c.K by have := c.hK; omega)
  have hcut := hreg.cut_lower (2 * rate c.K) (by positivity) hB hsort
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hcut
  have hmass := block_mass _ hreg hs hB hsort (fun p hp => (hpr p hp).1) (dvd_of_eq he)
    W (by rw [he]; exact hW)
  refine le_trans (sum_le_sum (fun s _ => pow_le_pow_left₀
    (mul_nonneg ht.le (Real.exp_pos _).le) hcut (cost H s))) ?_
  exact hmass.trans (hreg.bounds B hB.allowed _ le_rfl).2

theorem remove_power {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hd : p ∣ N)
    {s : Word ℤ} (h : Block (N*p) s) : Block N s := by
  let S := slice hN hp
  apply h.restrict
  by_contra hnew
  have hz := h.vanishing
  rw [rows_sum S coeff h.on] at hz
  have h0 := (FieldAxes.sum_dvd (E := ⊥) (M := N*p) (c := 1) S
    (inf_le_left.trans bot_le) hN hp (one_dvd _) (dvd_refl _) hd _
    (fun i => values_mem (fun z => IntermediateField.intCast_mem _ z) (row_on S s i))).mp hz
  have hs (i : Fin p) : row S s i = 0 :=
    good_zero ⟨row_on S s i, h0 i, h.row_free hnew S i⟩
  have he : s = 0 := by
    rw [← layer_sum S s]
    exact sum_eq_zero fun i _ => by rw [← row_restore S h.on i, hs]; simp
  obtain ⟨z,hz'⟩ := h.anchor
  rw [he] at hz'
  exact Multiset.notMem_zero _ hz'

/-- Every prime in a common order lies at or above Y. -/
def RoughOrder (Y m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Y ≤ p

theorem all_mass (c : Choice) (hdim : Dimension) (hH : 1 ≤ H)
    (hr : RoughOrder ((6*c.K*H)^(c.s*c.d)) m)
    (W : Finset (Word ℤ)) (hW : ∀ s ∈ W, Block m s) :
    (∑ s ∈ W, (rate c.K * Real.exp (-1)) ^ cost H s) ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hs : Squarefree m
    · exact squarefree_mass c hdim hH hr.1 hs hr.2 W hW
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hdiv⟩ := hs
    obtain ⟨u, hu⟩ := hdiv
    have he : m = (p*u)*p := by rw [hu]; ring
    have hN : 0 < p*u := Nat.pos_of_ne_zero (fun h => hr.1.ne' (by rw [he,h,zero_mul]))
    have hlt : p*u < m := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hN
    have hm : p*u ∣ m := by rw [he]; exact Nat.dvd_mul_right ..
    refine ih (p*u) hlt ⟨hN, fun q hq hq' => hr.2 q hq (hq'.trans hm)⟩ ?_
    intro s hs
    exact remove_power hN hp (Nat.dvd_mul_right ..) (he ▸ hW s hs)

end Coarse

open Coarse

/-- Normalized arrays with a witness for the common rough order and
with total rounded coefficient mass at most n. -/
def Arrays (H n Y : ℕ) : Set (Word ℤ) :=
  {s | ∃ m : ℕ, RoughOrder Y m ∧ Admissible H n m s}

theorem Block.lift {s : Word ℤ} {m M : ℕ} (h : Block m s) (hd : m ∣ M) :
    Block M s := by
  refine ⟨?_, h.unique, h.anchor, h.nz, h.vanishing, h.proper⟩
  intro q hq
  obtain ⟨d,rfl⟩ := hd
  rw [pow_mul, h.on q hq, one_pow]

theorem common_order {H n Y : ℕ} (W : Finset (Word ℤ)) (hW : ∀ s ∈ W, s ∈ Arrays H n Y) :
    ∃ m, RoughOrder Y m ∧ ∀ s ∈ W, Admissible H n m s := by
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨1, ⟨by decide, ?_⟩, by simp⟩
    intro p hp hd
    exact (hp.not_dvd_one hd).elim
  | @insert a W ha ih =>
    obtain ⟨m, hm, hs⟩ := ih (fun s h => hW _ (mem_insert_of_mem h))
    obtain ⟨u, hu, hb, hc⟩ := hW a (mem_insert_self _ _)
    refine ⟨m*u, ⟨Nat.mul_pos hm.1 hu.1, ?_⟩, ?_⟩
    · intro p hp h
      rcases hp.dvd_mul.mp h with hd | hd
      · exact hm.2 p hp hd
      · exact hu.2 p hp hd
    · intro s h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨hb.lift (Nat.dvd_mul_left ..), hc⟩
      · exact ⟨(hs _ h).1.lift (Nat.dvd_mul_right ..), (hs _ h).2⟩

end Unity.HeightUpper.Scalar
end
