import UniformCount.DoubleMinorBase
import UniformCount.Score

/-!
Counting a fibre of the three cosets by an injection. Once the outside slots
and x are fixed, subtract one valid y₀ from y. The difference z belongs to V,
as does x * z. At each new coordinate, store x if z is zero and leave a blank
if z is one. There are three choices at each such coordinate.
-/

namespace UniformCount.DoubleMinor

open Module
open scoped Classical

noncomputable section

local notation "𝔽" => ZMod 2

variable {ι : Type} [Fintype ι]
variable {V : Submodule 𝔽 (ι → 𝔽)} {B I J D : Finset ι}

abbrev Fibre (V : Submodule 𝔽 (ι → 𝔽)) (a b c : ι → 𝔽) :=
  {p : (ι → 𝔽) × (ι → 𝔽) //
    p.1 - a ∈ V ∧ p.2 - b ∈ V ∧ p.1 * p.2 - c ∈ V}

variable {a b c : ι → 𝔽}

/-- For each x and each list of outside bits, choose a single matching y₀. -/
private def reference (V : Submodule 𝔽 (ι → 𝔽)) (b c : ι → 𝔽)
    (K : Finset ι) (x : ι → 𝔽) (t : K → 𝔽) : ι → 𝔽 :=
  if h : ∃ y, y - b ∈ V ∧ x * y - c ∈ V ∧ project K y = t
  then Classical.choose h else 0

private def diff (K : Finset ι) (p : Fibre V a b c) : ι → 𝔽 :=
  p.val.2 - reference V b c K p.val.1 (project K p.val.2)

private theorem diff_spec (K : Finset ι) (p : Fibre V a b c) :
    diff K p ∈ V ∧ p.val.1 * diff K p ∈ V ∧ ∀ i ∈ K, diff K p i = 0 := by
  have ex : ∃ y, y - b ∈ V ∧ p.val.1 * y - c ∈ V ∧ project K y = project K p.val.2 :=
    ⟨p.val.2, p.property.2.1, p.property.2.2, rfl⟩
  unfold diff reference
  rw [dite_eq_left ex]
  obtain ⟨hy, hxy, hout⟩ := Classical.choose_spec ex
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using V.sub_mem p.property.2.1 hy
  · rw [mul_sub]
    simpa only [sub_sub_sub_cancel_right] using V.sub_mem p.property.2.2 hxy
  · intro i hi
    exact sub_eq_zero.mpr (congrFun hout.symm ⟨i, hi⟩)

private def symbol (x z : 𝔽) : Option 𝔽 := if z = 0 then some x else none

private theorem symbol_eq {x y z w : 𝔽} (h : symbol x z = symbol y w) :
    z = w ∧ (z = 0 → x = y) := by
  by_cases hz : z = 0 <;> by_cases hw : w = 0 <;> simp [symbol, hz, hw] at h ⊢
  · exact h
  · exact (bit_one z hz).trans (bit_one w hw).symm

private def encode (B I J D : Finset ι) (p : Fibre V a b c) :
    ((B \ I : Finset ι) → 𝔽) × ((B \ J : Finset ι) → 𝔽) × (D → Option 𝔽) :=
  (project (B \ I) p.val.1, project (B \ J) p.val.2,
    fun i => symbol (p.val.1 i) (diff (B \ J) p i))

private theorem encode_inj (hB : Determines V B) (h : Valid V B I J D) :
    Function.Injective (encode (V := V) (a := a) (b := b) (c := c) B I J D) := by
  intro p q hpq
  have hx : project (B \ I) p.val.1 = project (B \ I) q.val.1 := congrArg Prod.fst hpq
  have hy : project (B \ J) p.val.2 = project (B \ J) q.val.2 :=
    congrArg (fun t => t.2.1) hpq
  have hs (i : ι) (hi : i ∈ D) :
      diff (B \ J) p i = diff (B \ J) q i ∧
        (diff (B \ J) p i = 0 → p.val.1 i = q.val.1 i) :=
    symbol_eq (congrFun (congrArg (fun t => t.2.2) hpq) ⟨i, hi⟩)
  obtain ⟨hvp, hwp, hzp⟩ := diff_spec (B \ J) p
  obtain ⟨hvq, hwq, hzq⟩ := diff_spec (B \ J) q
  have hz : diff (B \ J) p = diff (B \ J) q := by
    apply h.right.eq_of_sub (V.sub_mem hvp hvq)
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (hzp i hi).trans (hzq i hi).symm
    · exact (hs i hi).1
  have hw : p.val.1 * diff (B \ J) p = q.val.1 * diff (B \ J) q := by
    apply hB.eq_of_sub (V.sub_mem hwp hwq)
    intro i hi
    simp only [Pi.mul_apply]
    by_cases hI : i ∈ I
    · have hJ : i ∈ B \ J := Finset.mem_sdiff.mpr ⟨hi, Finset.disjoint_left.mp h.disjoint hI⟩
      rw [hzp i hJ, hzq i hJ, mul_zero, mul_zero]
    · have eq : p.val.1 i = q.val.1 i := congrFun hx ⟨i, Finset.mem_sdiff.mpr ⟨hi, hI⟩⟩
      rw [eq, hz]
  have he : p.val.1 = q.val.1 := by
    have sub : p.val.1 - q.val.1 ∈ V := by
      simpa only [sub_sub_sub_cancel_right] using V.sub_mem p.property.1 q.property.1
    apply h.left.eq_of_sub sub
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact congrFun hx ⟨i, hi⟩
    · by_cases hz0 : diff (B \ J) p i = 0
      · exact (hs i hi).2 hz0
      · have ht := congrFun hw i
        rw [Pi.mul_apply, Pi.mul_apply, ← hz] at ht
        exact mul_right_cancel₀ hz0 ht
  apply Subtype.ext
  refine Prod.ext he ?_
  unfold diff at hz
  rw [he, hy] at hz
  exact sub_left_inj.mp hz

theorem fibre_card_nat (hB : Determines V B) (h : Valid V B I J D) (a b c : ι → 𝔽) :
    Nat.card (Fibre V a b c) ≤ 2 ^ (B.card - D.card) *
      (2 ^ (B.card - D.card) * 3 ^ D.card) := by
  have hc := Nat.card_le_card_of_injective _
    (encode_inj (a := a) (b := b) (c := c) hB h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_option, ZMod.card, Finset.card_sdiff_of_subset h.left_sub,
    Finset.card_sdiff_of_subset h.right_sub, h.left_card, h.right_card] using hc

theorem fibre_bound (hB : Determines V B) (h : Valid V B I J D) (a b c : ι → 𝔽) :
    (Nat.card (Fibre V a b c) : ℝ) ≤ (2 : ℝ) ^ (2 * B.card) * (3 / 4) ^ D.card := by
  have hD : D.card ≤ B.card := h.left_card ▸ Finset.card_le_card h.left_sub
  calc
    _ ≤ (2 : ℝ) ^ (B.card - D.card) * (2 ^ (B.card - D.card) * 3 ^ D.card) := by
      exact_mod_cast fibre_card_nat hB h a b c
    _ = _ := by
      rw [show 2 * B.card = (B.card - D.card) + (B.card - D.card) + 2 * D.card by omega,
        pow_add, pow_add, pow_mul, mul_assoc (_ * _), ← mul_pow ((2 : ℝ)^2) (3/4)]
      norm_num [mul_assoc]

end

end UniformCount.DoubleMinor
