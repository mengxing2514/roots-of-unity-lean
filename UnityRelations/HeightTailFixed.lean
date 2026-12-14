module

public import UnityRelations.HeightTailWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At fixed projected multiset and fixed final coefficient, forgetting
the within-row order is the only factorial loss. -/

@[expose] public section
noncomputable section

namespace Unity.HeightTail
open Finset Unity.Variable Unity.HeightModuli Unity.VariableCounting
open scoped Classical

variable {P H k : ℕ} {K : ℝ}

def Witness (H : ℕ) (z : Fin (k+1) → ℂ) (c : Fin (k+1) → ℤ) : Prop :=
  z ∈ Bounded H (k+1) ∧ (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ H) ∧
    Minimal (fun i => (c i : ℂ) * z i)

def trace (P : ℕ) (z : Fin (k+1) → ℂ) : Multiset ℂ :=
  coarse (n P (k+1)) (m P (k+1)) (d P (k+1)) z

theorem fixed (hK : 1 ≤ K) (hP : 2 ≤ P) (hb : TailBound K P H (k+1))
    (F : Finset (Fin (k+1) → ℂ)) (c : (Fin (k+1) → ℂ) → Fin (k+1) → ℤ)
    (hc : ∀ z ∈ F, Witness H z (c z)) (T : Multiset ℂ) (l : ℤ)
    (ht : ∀ z ∈ F, trace P z = T ∧ c z (Fin.last k) = l) :
    (F.card : ℝ) ≤ (k.factorial : ℝ) * (K * Real.log (2 * (P : ℝ))) ^ k := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · have hk := zero_le_one.trans hK
    have hl : 0 ≤ Real.log (2 * (P : ℝ)) :=
      Real.log_nonneg (by
        have h : (2 : ℝ) ≤ P := by exact_mod_cast hP
        linarith)
    rw [card_empty, Nat.cast_zero]
    positivity
  let a := n P (k+1)
  let b := m P (k+1)
  let D := d P (k+1)
  let I := tags a b T
  let M := packet (k := k) a b D I
  have hab : a.Coprime b := coprime_nm P _
  have hd : (a*b).Coprime D := coprime_nm_d P _
  have hr (z) (hz : z ∈ F) : ∀ i, z i ^ (a*b*D) = 1 :=
    HeightModuli.root P (Nat.succ_pos k) (hc z hz).1
  have he (z) (hz : z ∈ F) : coarse a b D z = T := (ht z hz).1
  have hT : ∀ x ∈ T, x ^ (a*b) = 1 := by
    rw [← he v hv]
    exact coarse_root hd (hr v hv)
  have hlen : T.card = k := by rw [← he v hv, coarse_card]
  have hM : ((F.image M).card : ℝ) ≤ (K * Real.log (2 * (P : ℝ))) ^ k := by
    apply hb (fun i : I => i.val) Subtype.val_injective (tags_root hab hT)
      (RoughRows.rows a b I T) (mid_root hab hT) ((mid_card a b T).trans hlen) (-(l : ℂ))
    intro U hU
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hU
    obtain ⟨hw, hcoeff, hmin⟩ := hc z hz
    refine ⟨fun i : I => labelled a b D z (c z) i.val, labelled_map _ _ _ I z (c z),
      packet_mid hab hd (hr z hz) (he z hz), fun i => letter_bounds hab hd (hr z hz) hcoeff i.val,
      fun i => labelled_free hab hd (hr z hz) hmin i.val, ?_⟩
    exact (labelled_total hab hd (hr z hz) hw.1 hmin (he z hz)).trans
      (by rw [(ht z hz).2])
  have hsub : F.image tail ⊆ (F.image M).image (unpack I) := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨M z, mem_image_of_mem M hz, unpack_packet hab hd (hr z hz) (he z hz)⟩
  have hcard := (card_le_card hsub).trans card_image_le
  have ho := (Nat.cast_le (α := ℝ)).mpr (ordered F (fun z hz => (hc z hz).1.1))
  rw [Nat.cast_mul] at ho
  exact ho.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcard).trans hM) (Nat.cast_nonneg _))

end Unity.HeightTail
