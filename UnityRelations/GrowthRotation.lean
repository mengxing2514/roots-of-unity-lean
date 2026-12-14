module

public import UnityRelations.GrowthRotationDefs
public import UnityRelations.GrowthCount
import UnityRelations.MarkedRows
import UnityRelations.GrowthSubstitution

/-!
Count rotation classes using a distinguished occurrence of `-1`.
Normalizing one term gives a representative of this form. Within a
fixed class there are at most as many such representatives as there
are roots in the support, even when some roots occur repeatedly.
-/

@[expose] public section
noncomputable section

namespace Unity.Growth

open Unity.RootColour Unity.Words
open scoped Classical


/-- Two multisets differ by one common rotation through a root of unity. -/
def Rotates (s t : Multiset ℂ) : Prop :=
  ∃ z : ℂ, IsRoot z ∧ s.map (fun x => z * x) = t

private theorem inv_root {z : ℂ} (hz : IsRoot z) : IsRoot z⁻¹ := by
  obtain ⟨n, hn, he⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, he, inv_one]⟩

theorem rotates_equivalence : Equivalence Rotates := by
  constructor
  · intro s
    exact ⟨1, ⟨1, Nat.one_pos, one_pow _⟩, by simp⟩
  · rintro s _ ⟨z, hz, rfl⟩
    refine ⟨z⁻¹, inv_root hz, ?_⟩
    simp [Multiset.map_map, inv_mul_cancel_left₀ hz.ne_zero]
  · rintro s _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨b * a, root_mul hb ha, ?_⟩
    simp [Multiset.map_map, mul_assoc]

abbrev MinimalWord (k : ℕ) := {s : Multiset ℂ // s.card = k ∧ Minimal s}

def rotationSetoid (k : ℕ) : Setoid (MinimalWord k) :=
  Setoid.comap (fun s : MinimalWord k => s.val) ⟨Rotates, rotates_equivalence⟩

/-- Genuine rotation classes of minimal multisets of weight `k`. -/
abbrev RotationClass (k : ℕ) := Quotient (rotationSetoid k)

def N (k : ℕ) : ℕ := Nat.card (RotationClass k)

private def markedClass {n : ℕ} (s : ↥(words n)) : RotationClass (n + 1) :=
  Quotient.mk _ ⟨(-1) ::ₘ s.val, by
    obtain ⟨hc, hr, hs, hf⟩ := mem_words.mp s.property
    have hone : IsRoot (1 : ℂ) := ⟨1, Nat.one_pos, one_pow _⟩
    exact ⟨by rw [Multiset.card_cons, hc], (minimal_cons_iff _ _).mpr
      ⟨hone.neg, hr, by simpa using hs, hf⟩⟩⟩

private theorem marked_surj (n : ℕ) : Function.Surjective (@markedClass n) := by
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨t, hc, hm⟩
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm.1
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨ha, hr, hs, hf⟩ := (minimal_cons_iff _ _).mp hm
  let b := (-a)⁻¹
  have hb : IsRoot b := inv_root ha.neg
  have hba : b * a = -1 := by simp [b, ha.ne_zero]
  let u := Marked.scale b s
  have hu : u ∈ words n := by
    apply mem_words.mpr
    refine ⟨?_, ?_, ?_, Marked.scale_free hb.ne_zero hf⟩
    · rw [Multiset.card_cons] at hc
      exact (Multiset.card_map _ _).trans (Nat.succ.inj hc)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      exact root_mul hb (hr _ hx)
    · rw [show u = Marked.scale b s from rfl, Marked.scale_sum, hs]
      exact inv_mul_cancel₀ ha.neg.ne_zero
  refine ⟨⟨u, hu⟩, Eq.symm (Quotient.sound ?_)⟩
  refine ⟨b, hb, ?_⟩
  change (a ::ₘ s).map (fun z => b * z) = (-1) ::ₘ u
  rw [Multiset.map_cons, hba]
  rfl

theorem rotation_finite (k : ℕ) : Finite (RotationClass k) := by
  cases k with
  | zero =>
    have he : IsEmpty (RotationClass 0) :=
      ⟨fun q => Quotient.inductionOn q fun x => x.property.2.1
        (Multiset.card_eq_zero.mp x.property.1)⟩
    infer_instance
  | succ n => exact Finite.of_surjective _ (marked_surj n)

private theorem fibre_le {n : ℕ} (q : RotationClass (n + 1)) :
    Nat.card {s : ↥(words n) // markedClass s = q} ≤ n + 1 := by
  obtain ⟨t, rfl⟩ := marked_surj n q
  let A := {s : ↥(words n) // markedClass s = markedClass t}
  let m := (-1 : ℂ) ::ₘ t.val
  have hrot (s : A) : Rotates ((-1) ::ₘ s.val.val) m := Quotient.exact s.property
  let r (s : A) := (hrot s).choose
  have hr (s : A) : IsRoot (r s) := (hrot s).choose_spec.1
  have hmap (s : A) : ((-1) ::ₘ s.val.val).map (fun z => r s * z) = m :=
    (hrot s).choose_spec.2
  -- Record the image of the marked occurrence. Knowing it determines the rotation.
  let f (s : A) : ↥m.toFinset := ⟨r s * (-1), by
    apply Multiset.mem_toFinset.mpr
    rw [← hmap s]
    exact Multiset.mem_map.mpr ⟨-1, Multiset.mem_cons_self _ _, rfl⟩⟩
  have hf : Function.Injective f := by
    intro s u h
    have he : r s * (-1) = r u * (-1) := congrArg Subtype.val h
    have hru : r s = r u := by simpa using he
    have heq := hmap s
    rw [hru, ← hmap u] at heq
    have hsu := Multiset.map_injective (mul_right_injective₀ (hr u).ne_zero) heq
    exact Subtype.ext (Subtype.ext ((Multiset.cons_inj_right _).mp hsu))
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  apply m.toFinset_card_le.trans
  exact le_of_eq (by rw [show m = (-1 : ℂ) ::ₘ t.val from rfl, Multiset.card_cons,
    (mem_words.mp t.property).1])

/-- Marking an occurrence costs at most the length of the multiset. -/
theorem rotation_bounds (n : ℕ) :
    (N (n + 1) : ℝ) ≤ count false n ∧
      count false n ≤ ((n : ℝ) + 1) * N (n + 1) := by
  let _ : Fintype (RotationClass (n + 1)) := @Fintype.ofFinite _ (rotation_finite _)
  have hl : N (n + 1) ≤ Nat.card ↥(words n) :=
    Nat.card_le_card_of_surjective _ (marked_surj n)
  have hu : Nat.card ↥(words n) ≤ (n + 1) * N (n + 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (@markedClass n)), Nat.card_sigma]
    calc
      _ ≤ ∑ _q : RotationClass (n + 1), (n + 1) :=
        Finset.sum_le_sum fun i _ => fibre_le i
      _ = _ := by simp [N, Nat.card_eq_fintype_card, Nat.mul_comm]
  have hc : count false n = (Nat.card ↥(words n) : ℝ) := by
    simp [count, Nat.card_eq_fintype_card]
  rw [hc]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

end Unity.Growth
