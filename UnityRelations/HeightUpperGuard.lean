module

public import UnityRelations.AxisEstimates
public import UnityRelations.PrimeProducts

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Rough

open Finset
open scoped Classical

open Unity.MomentInsertion Unity.MergedAxes Unity.MomentInduction Unity.EntropyGain
open Unity.PrimeProducts

/-! Insert all small odd prime axes as a measuring device. The
potential excludes every merge that would enter the reserved range. -/

def pad (z : ℕ) : List ℕ := (z.primesLE.erase 2).toList

structure Guard where
  z : ℕ
  β : ℝ
  hZ : cutoff theta 65536 < z
  hβ : 1 < β
  hscale : (fraction theta) ^ (-β) ≤ 2

namespace Guard

variable (g : Guard)

theorem z_ge : 65536 ≤ g.z := le_trans (le_trans (le_max_right 1 _)
  (le_max_left _ _)) g.hZ.le

structure Holds (B : List ℕ) : Prop where
  allowed : Allowed (fraction theta) B
  padded : Allowed (fraction theta) (B ++ pad g.z)
  lower : ∀ p ∈ B, g.z ≤ p
  budget : potential g.β 1 B < MomentInsertion.weight g.β (2 * g.z)

theorem pad_mem {p : ℕ} (h : p ∈ pad g.z) : p.Prime ∧ 3 ≤ p ∧ p ≤ g.z := by
  obtain ⟨hne, hp⟩ := mem_erase.mp (mem_toList.mp h)
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hpr, by have := hpr.two_le; omega, hle⟩

theorem pad_rank :
    Real.log (g.z : ℝ) / 4 ≤ ((pad g.z).prod : ℝ) /
      (((pad g.z).map (fun p => (p - 1 : ℕ))).prod : ℝ) := by
  let s := g.z.primesLE.erase 2
  have hs : ∀ p ∈ s, p.Prime := fun p hp =>
    (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2
  have h := (erased_prime_bounds (show 2 ≤ g.z by have := g.z_ge; omega) 2).1
  rw [totient_prod hs] at h
  change _ ≤ (s.toList.prod : ℝ) / ((s.toList.map (fun p => (p - 1 : ℕ))).prod : ℝ)
  rw [prod_toList, ← List.prod_toFinset _ (nodup_toList s), toList_toFinset]
  exact h

variable {g} {B C T : List ℕ} {p q r : ℕ}

private theorem budget_step (h : g.Holds B) (m : Move (fraction theta) B C) :
    potential g.β 1 C < MomentInsertion.weight g.β (2 * g.z) :=
  (potential_step (by linarith only [half_lt_fraction theta_pos])
    (by linarith only [g.hβ]) g.hscale le_rfl m).trans_lt h.budget

theorem Holds.perm (h : g.Holds B) (e : B.Perm C) : g.Holds C :=
  ⟨allowed_perm h.allowed e, allowed_perm h.padded (e.append_right _),
    fun p hp => h.lower p (e.mem_iff.mpr hp), budget_step h (.reorder e)⟩

theorem Holds.tail (h : g.Holds (p :: B)) : g.Holds B :=
  ⟨allowed_tail h.allowed, allowed_tail h.padded, fun q hq => h.lower q (List.mem_cons_of_mem p hq),
    budget_step h (.delete _ _)⟩

theorem Holds.prefix (h : g.Holds (B ++ T)) : g.Holds B := by
  have ha := h.perm List.perm_append_comm
  clear h
  induction T with
  | nil => exact ha
  | cons p T ih => exact ih ha.tail

theorem Holds.merge (h : g.Holds (p :: q :: B)) (hp : q ≤ p)
    (hq : peak B ≤ q) (hu : r ≤ q) (hl : fraction theta * q ≤ (r : ℝ)) :
    g.Holds (r :: B) := by
  have hq1 := (peak_pos B).trans hq
  have hp1 := hq1.trans hp
  have hm : 0 ≤ mass g.β 1 B := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hx
    split <;> [exact weight_nonneg _ _; exact le_rfl]
  have hb := h.budget
  have hpk : peak (p :: q :: B) = p := by
    change max p (max q (peak B)) = p
    rw [max_eq_left hq, max_eq_left hp]
  rw [potential, hpk, max_eq_right hp1] at hb
  simp only [mass, List.map_cons, List.sum_cons, ite_eq_left hp1, ite_eq_left hq1] at hb hm
  have hqz : 2 * g.z < q := by
    by_contra! hn
    have hh := weight_decreasing (by linarith only [g.hβ] : 0 ≤ g.β) hq1 hn
    linarith only [hh, hm, hb]
  have hrz : g.z ≤ r := by
    have hh : (2 : ℝ) * g.z < q := by exact_mod_cast hqz
    have hi := mul_le_mul_of_nonneg_right (half_lt_fraction theta_pos).le (Nat.cast_nonneg q)
    exact_mod_cast (show (g.z : ℝ) ≤ r by linarith only [hh, hl, hi])
  have hbq : peak (B ++ pad g.z) ≤ q := by
    apply peak_le_of_forall hq1
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (le_peak hi).trans hq
    · exact (g.pad_mem hi).2.2.trans (by omega)
  have m := Move.merge p q r B hp hq hu hl
  refine ⟨allowed_step h.allowed m, allowed_step h.padded (.merge p q r _ hp hbq hu hl),
    ?_, budget_step h m⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact hrz
  · exact h.tail.tail.lower _ hi

theorem Holds.sorted {P : List ℕ} {d : ℕ} (h : g.Holds (r :: B))
    (e : P ++ d :: T = (B ++ [r]).insertionSort (· ≤ ·)) :
    g.Holds (d :: P) ∧ peak P ≤ d ∧ P.length ≤ B.length := by
  have perm : (P ++ d :: T).Perm (r :: B) := by
    rw [e]
    exact (List.perm_insertionSort _ _).trans
      (List.perm_append_comm (l₁ := B) (l₂ := [r]))
  have hs : g.Holds ((P ++ [d]) ++ T) := by
    simpa only [List.append_assoc, List.singleton_append] using h.perm perm.symm
  exact ⟨hs.prefix.perm (List.perm_append_comm (l₁ := P) (l₂ := [d])),
    (ordered_prefix (half_lt_fraction theta_pos) h.allowed e).2⟩

theorem Holds.of_primes (hd : B.Nodup) (hp : ∀ p ∈ B, p.Prime ∧ g.z < p)
    (hs : mass g.β 1 B < MomentInsertion.weight g.β (2 * g.z)) : g.Holds B := by
  have hprime : ∀ p ∈ B, p.Prime ∧ 3 ≤ p := fun p h =>
    ⟨(hp p h).1, by have := (hp p h).2; have := g.z_ge; omega⟩
  have hdis : List.Disjoint B (pad g.z) := by
    intro p h h'
    exact (not_le.mpr (hp p h).2) (g.pad_mem h').2.2
  refine ⟨prime_allowed _ hd hprime, ?_, fun p h => (hp p h).2.le,
    (sub_le_self _ (weight_nonneg _ _)).trans_lt hs⟩
  refine prime_allowed _ (List.nodup_append.mpr ⟨hd, nodup_toList _, fun _ ha _ hb e => hdis ha (e.symm ▸ hb)⟩) ?_
  intro p h
  rcases List.mem_append.mp h with h | h
  · exact hprime p h
  · exact ⟨(g.pad_mem h).1, (g.pad_mem h).2.1⟩

end Guard

end Unity.HeightUpper.Rough
end
