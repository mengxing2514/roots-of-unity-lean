import UniformCount.Parts

/-!
Count the unmatched parts in two partitions by passing to any common
coarsening. A coarse part contains at least three fine parts in total
unless it is itself common to both partitions.
-/

namespace UniformCount.Parts

open Finset
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι Ω : Type}

def Refines (P R : Parts ι) : Prop :=
  ∀ i j, P.piece i = P.piece j → R.piece i = R.piece j

variable {P Q R : Parts ι}

private def inside (P : Parts ι) (t : Finset ι) :=
  P.parts.filter (fun u => u ⊆ t)

private theorem Refines.piece_sub (h : P.Refines R) {t : Finset ι}
    (ht : t ∈ R.parts) {i : ι} (hi : i ∈ t) : P.piece i ⊆ t := by
  intro j hj
  exact (R.piece_eq_iff ht).mp
    ((h j i ((P.mem_piece_iff j i).mp hj)).trans (R.piece_eq_of_mem ht hi))

private theorem Refines.inside_count (h : P.Refines R) {t : Finset ι}
    (ht : t ∈ R.parts) :
    0 < (inside P t).card ∧ ((inside P t).card ≤ 1 → t ∈ P.parts) := by
  obtain ⟨i, hi⟩ := R.nonempty t ht
  have part (j : ι) (hj : j ∈ t) : P.piece j ∈ inside P t :=
    mem_filter.mpr ⟨P.piece_mem j, h.piece_sub ht hj⟩
  refine ⟨card_pos.mpr ⟨_, part i hi⟩, ?_⟩
  intro hone
  have ht' : t ⊆ P.piece i := by
    intro j hj
    exact (P.mem_piece_iff j i).mpr (card_le_one.mp hone _ (part j hj) _ (part i hi))
  rw [Finset.Subset.antisymm ht' (h.piece_sub ht hi)]
  exact P.piece_mem i

private theorem Refines.sum_inside (h : P.Refines R) :
    ∑ t ∈ R.parts, (inside P t).card = P.parts.card := by
  simp only [inside, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ P.parts, (1 : ℕ) := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨i, hi⟩ := P.nonempty u hu
      calc
        _ = ∑ t ∈ R.parts, if R.piece i = t then 1 else 0 := by
          apply sum_congr rfl
          intro t ht
          have iff : u ⊆ t ↔ R.piece i = t := by
            refine ⟨fun hus => R.piece_eq_of_mem ht (hus hi), ?_⟩
            intro he
            rw [← P.piece_eq_of_mem hu hi]
            exact h.piece_sub ht ((R.piece_eq_iff ht).mp he)
          simp only [iff]
        _ = 1 := by rw [sum_ite_eq, ite_eq_left (R.piece_mem i)]
    _ = _ := by simp

theorem common_coarse_count (hP : P.Refines R) (hQ : Q.Refines R) :
    3 * R.parts.card ≤ P.parts.card + Q.parts.card + (P.parts ∩ Q.parts).card := by
  have hlocal (t : Finset ι) (ht : t ∈ R.parts) :
      3 ≤ (inside P t).card + (inside Q t).card +
        (if t ∈ P.parts ∩ Q.parts then 1 else 0) := by
    obtain ⟨h1, h2⟩ := hP.inside_count ht
    obtain ⟨h3, h4⟩ := hQ.inside_count ht
    split
    · omega
    · next hn =>
      by_cases hp : (inside P t).card ≤ 1
      · have nq : ¬ (inside Q t).card ≤ 1 := fun hq => hn (mem_inter.mpr ⟨h2 hp, h4 hq⟩)
        omega
      omega
  have hall := Finset.sum_le_sum hlocal
  rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib,
    hP.sum_inside, hQ.sum_inside, ← card_filter] at hall
  exact hall.trans (Nat.add_le_add_left (card_le_card (fun t ht => (mem_filter.mp ht).2)) _)

theorem unmatched_le (hP : P.Refines R) (hQ : Q.Refines R) :
    (P.parts \ Q.parts).card + (Q.parts \ P.parts).card + 6 * R.parts.card ≤
      3 * (P.parts.card + Q.parts.card) := by
  have h := common_coarse_count hP hQ
  have h₁ := card_sdiff_add_card_inter P.parts Q.parts
  have h₂ := card_sdiff_add_card_inter Q.parts P.parts
  rw [Finset.inter_comm Q.parts P.parts] at h₂
  omega

end

end UniformCount.Parts
