module

public import UnityRelations.RootColour
public import UnityRelations.ColourTransfer
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! The quantities in Theorem 1.3, with the finite cardinal comparison and
the coefficient-box injection used in the lower bound. -/

namespace Unity.Colouring13

open Finset
open scoped Classical
noncomputable section

abbrev Root := {z : ℂ // RootColour.IsRoot z}

/-- No bounded integer cancellation on a finite support consisting of
members of S. The index type is the set of complex roots of unity. -/
def Independent (H : ℕ) (S : Set Root) : Prop :=
  ∀ (T : Finset Root), (↑T : Set Root) ⊆ S →
    ∀ a : Root → ℤ, (∀ z ∈ T, |a z| ≤ (H : ℤ)) →
      (∑ z ∈ T, (a z : ℂ) * (z : ℂ)) = 0 → ∀ z ∈ T, a z = 0

theorem Independent.monotone_set {H : ℕ} {S T : Set Root}
    (hi : Independent H T) (hst : S ⊆ T) : Independent H S := by
  intro F hF a ha hsum z hz
  exact hi F (hF.trans hst) a ha hsum z hz

theorem Independent.mono_height {H K : ℕ} (hk : H ≤ K) {S : Set Root}
    (hi : Independent K S) : Independent H S := by
  intro F hF a ha hsum z hz
  exact hi F hF a (fun x hx => (ha x hx).trans (by exact_mod_cast hk)) hsum z hz

theorem singleton_independent (H : ℕ) (z : Root) :
    Independent H {z} := by
  intro T hT a _ hsum x hx
  have hxz : x = z := Set.mem_singleton_iff.mp (hT hx)
  have hT' : T = {z} := by
    apply Finset.Subset.antisymm
    · intro y hy
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hT hy))
    · intro y hy
      have h := Finset.mem_singleton.mp hy
      rwa [h, ← hxz]
  have hm : (a z : ℂ) * (z : ℂ) = 0 := by simpa [hT'] using hsum
  rw [hxz]
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right z.2.ne_zero)

/-- Maximum size of a bounded-independent subset of a given finite set. -/
def alpha (H : ℕ) (S : Finset Root) : ℕ :=
  (S.powerset.filter (fun T : Finset Root => Independent H (↑T : Set Root))).sup Finset.card

theorem card_le_alpha {H : ℕ} {S T : Finset Root}
    (hs : T ⊆ S) (hi : Independent H (↑T : Set Root)) : T.card ≤ alpha H S := by
  unfold alpha
  have hh : T ∈ (S.powerset.filter (fun T : Finset Root => Independent H (↑T : Set Root))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hi⟩
  exact Finset.le_sup (f := Finset.card) hh

theorem alpha_le_card (H : ℕ) (S : Finset Root) : alpha H S ≤ S.card := by
  unfold alpha
  apply Finset.sup_le
  intro T hT
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

theorem alpha_pos (H : ℕ) {S : Finset Root} (hs : S.Nonempty) :
    0 < alpha H S := by
  obtain ⟨z, hz⟩ := hs
  have h := card_le_alpha (Finset.singleton_subset_iff.mpr hz)
    (show Independent H (↑({z} : Finset Root) : Set Root) by
      simpa using singleton_independent H z)
  rw [Finset.card_singleton] at h
  omega

/-- A partition into at most q colours; unused colours are allowed. -/
def Palette (H q : ℕ) : Prop :=
  ∃ c : Root → Fin q, ∀ t, Independent H {z | c z = t}

def chromatic (H : ℕ) : ℕ := sInf {q : ℕ | Palette H q}

def ratios (H : ℕ) : Set ℝ :=
  {x | ∃ S : Finset Root, S.Nonempty ∧ x = (S.card : ℝ) / (alpha H S : ℝ)}

def fractional (H : ℕ) : ℝ := sSup (ratios H)

theorem card_le_palette_mul_alpha {H q : ℕ} (hp : Palette H q)
    (S : Finset Root) : S.card ≤ q * alpha H S := by
  obtain ⟨c, hc⟩ := hp
  have hcount : S.card = ∑ t : Fin q, (S.filter (fun z => c z = t)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hcount]
  calc
    _ ≤ ∑ _t : Fin q, alpha H S := by
      apply Finset.sum_le_sum
      intro t _
      apply card_le_alpha (Finset.filter_subset _ _)
      exact (hc t).monotone_set (fun z hz => (Finset.mem_filter.mp hz).2)
    _ = _ := by simp

theorem ratio_le_palette {H q : ℕ} (hp : Palette H q)
    {x : ℝ} (hx : x ∈ ratios H) : x ≤ q := by
  obtain ⟨S, hs, rfl⟩ := hx
  have ha : 0 < (alpha H S : ℝ) := by exact_mod_cast alpha_pos H hs
  rw [div_le_iff₀ ha]
  exact_mod_cast card_le_palette_mul_alpha hp S

theorem ratios_nonempty (H : ℕ) : (ratios H).Nonempty := by
  let z : Root := ⟨1, ⟨1, Nat.one_pos, by simp⟩⟩
  exact ⟨_, {z}, Finset.singleton_nonempty _, rfl⟩

theorem fractional_le_palette {H q : ℕ} (hp : Palette H q) :
    fractional H ≤ q :=
  csSup_le (ratios_nonempty H) fun _ hx => ratio_le_palette hp hx

theorem ratio_le_fractional {H q : ℕ} (hp : Palette H q) {x : ℝ} (hx : x ∈ ratios H) :
    x ≤ fractional H :=
  le_csSup (⟨q, fun _ hx' => ratio_le_palette hp hx'⟩ : BddAbove (ratios H)) hx

theorem palette_chromatic {H : ℕ} (h : ∃ q, Palette H q) : Palette H (chromatic H) := by
  change sInf {q : ℕ | Palette H q} ∈ {q : ℕ | Palette H q}
  exact Nat.sInf_mem (show Set.Nonempty {q : ℕ | Palette H q} from h)

theorem fractional_le_chromatic {H : ℕ} (h : ∃ q, Palette H q) :
    fractional H ≤ chromatic H := fractional_le_palette (palette_chromatic h)

/-- A separately stated target, so that a checked component cannot be
mistaken for the fully quantified theorem. -/
def Target : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H →
    (∃ q, Palette H q) ∧
    2 * Real.exp Real.eulerMascheroniConstant * Real.log ((H : ℝ) + 1) ≤ fractional H ∧
    fractional H ≤ (chromatic H : ℝ) ∧
    (chromatic H : ℝ) ≤
      2 * Real.exp Real.eulerMascheroniConstant * Real.log ((H : ℝ) + 1) +
        C * Real.log (Real.log (3 * (H : ℝ)))

section DigitBox

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V] {H : ℕ}

def digitSum (u : I → V) (a : I → Fin (H + 1)) : V :=
  ∑ i, ((a i).val : ℚ) • u i

/-- A bounded-independent family gives an injective (H+1)-ary coefficient box. -/
theorem digitSum_injective {u : I → V}
    (hu : ColourTransfer.BoundedIndependent H u Set.univ) :
    Function.Injective (digitSum (H := H) u) := by
  intro a b hab
  let c : I → ℤ := fun i => ((a i).val : ℤ) - (b i).val
  have hc (i : I) : |c i| ≤ (H : ℤ) := by
    have ha : (a i).val ≤ H := Nat.le_of_lt_succ (a i).isLt
    have hb : (b i).val ≤ H := Nat.le_of_lt_succ (b i).isLt
    dsimp [c]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hs : (∑ i, (c i : ℚ) • u i) = 0 := by
    have hz := sub_eq_zero.mpr hab
    simpa only [digitSum, c, Int.cast_sub, Int.cast_natCast, sub_smul,
      Finset.sum_sub_distrib] using hz
  have hr := hu c hc (by simp) hs
  funext i
  apply Fin.ext
  have hi := sub_eq_zero.mp (hr i)
  exact_mod_cast hi

end DigitBox

end
end Unity.Colouring13
