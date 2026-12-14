module

public import UnityRelations.HeightEdgesDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Order a support of a prescribed sum, then append a distinguished last
root. The witnesses are not counted as part of the output. -/
noncomputable section
namespace Unity.HeightLower

open Unity.RootColour Unity.Variable Finset
open scoped Classical

variable {n H : ℕ} {S : Finset ℂ}

/-- The coefficient and subsum conditions on a support of sum one. -/
def Witness (H : ℕ) (S : Finset ℂ) : Prop :=
  ∃ b : ℂ → ℤ, (∀ z ∈ S, b z ≠ 0 ∧ (b z).natAbs ≤ H) ∧
    (∑ z ∈ S, (b z : ℂ) * z) = 1 ∧
    ∀ A ⊆ S, A.Nonempty → (∑ z ∈ A, (b z : ℂ) * z) ≠ 0

structure Ready (H n : ℕ) (S : Finset ℂ) : Prop where
  card : S.card = n
  roots : ∀ z ∈ S, IsRoot z
  avoid : 1 ∉ S
  witness : Witness H S

private theorem last_of_sum (i : Fin (n+1)) (hi : i.val + 1 = n+1) : i = Fin.last n :=
  Fin.ext (Nat.succ.inj hi)

/-- A zero subsum using the last term would have a nonempty zero complement. -/
theorem minimal_last (w : Fin (n+1) → ℂ) (h : ∑ i, w i = 0)
    (hfree : ∀ A : Finset (Fin n), A.Nonempty → (∑ i ∈ A, w i.castSucc) ≠ 0) :
    Minimal w := by
  have hz (I : Finset (Fin (n+1))) (hI : I.Nonempty) (hn : Fin.last n ∉ I) :
      (∑ i ∈ I, w i) ≠ 0 := by
    let A := univ.filter (fun i : Fin n => i.castSucc ∈ I)
    have hA : A.Nonempty := by
      obtain ⟨i, hi⟩ := hI
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (show i ≠ Fin.last n from
        fun he => hn (he ▸ hi))
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have he : (∑ i ∈ I, w i) = ∑ j ∈ A, w j.castSucc := by
      calc
        _ = ∑ i, if i ∈ I then w i else 0 := by simp
        _ = _ := by rw [Fin.sum_univ_castSucc, ite_eq_right hn, add_zero, ← sum_filter]
    rw [he]
    exact hfree A hA
  refine ⟨h, ?_⟩
  intro I hI hproper
  by_cases hi : Fin.last n ∈ I
  · have hne : Iᶜ.Nonempty := by
      by_contra he
      apply hproper
      ext i
      simp only [mem_univ, iff_true]
      by_contra hi
      exact he ⟨i, mem_compl.mpr hi⟩
    intro he
    apply hz Iᶜ hne (fun hx => mem_compl.mp hx hi)
    have hsum := sum_add_sum_compl I w
    rwa [he, zero_add, h] at hsum
  · exact hz I hI hi

def appendOne (u : Fin n → ℂ) : Fin (n+1) → ℂ := Fin.snoc u 1

theorem append_distinct (hh : 1 ≤ H) (hS : Ready H n S) (u : Fin n → ℂ)
    (hu : Function.Injective u) (huS : univ.image u = S) :
    appendOne u ∈ Distinct H (n + 1) := by
  obtain ⟨b, hb, hsum, hfree⟩ := hS.witness
  have hmem (i) : u i ∈ S := huS ▸ mem_image_of_mem u (mem_univ i)
  let c : Fin (n+1) → ℤ := Fin.snoc (fun i => b (u i)) (-1)
  let w (i : Fin (n+1)) : ℂ := (c i : ℂ) * appendOne u i
  have hw (i : Fin n) : w i.castSucc = (b (u i) : ℂ) * u i := by
    simp only [w, c, appendOne, Fin.snoc_castSucc]
  refine ⟨?_, ?_, Fin.snoc_injective_of_injective hu ?_, c, ?_, ?_, ?_⟩
  · intro i hi
    rw [last_of_sum i hi, appendOne, Fin.snoc_last]
  · intro i
    induction i using Fin.lastCases with
    | last => exact ⟨1, by decide, by simp [appendOne]⟩
    | cast i => simpa [appendOne] using hS.roots _ (hmem i)
  · rintro ⟨i, hi⟩
    exact hS.avoid (hi ▸ hmem i)
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [c] using hh
    | cast i => simpa [c] using hb _ (hmem i)
  · intro i hi
    rw [last_of_sum i hi]
    simp [c]
  · apply minimal_last w
    · rw [← huS, sum_image hu.injOn] at hsum
      rw [Fin.sum_univ_castSucc]
      simp only [hw, hsum]
      simp [w, c, appendOne]
    · intro A hA
      have h := hfree (A.image u) (by rw [← huS]; exact image_mono u (subset_univ _))
        (hA.image u)
      rw [sum_image hu.injOn] at h
      simpa only [hw] using h

/-- Distinct supports give disjoint sets of orderings. -/
theorem order_all (hh : 1 ≤ H) (T : Finset (Finset ℂ))
    (ht : ∀ S ∈ T, Ready H n S) :
    ∃ A : Finset (Fin (n+1) → ℂ), (∀ z ∈ A, z ∈ Distinct H (n+1)) ∧
      A.card = n.factorial * T.card := by
  let e (s : T) : Fin n ≃ s.val :=
    Fintype.equivOfCardEq (by simp [(ht _ s.property).card])
  let u (s : T) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℂ := (e s (σ i)).val
  have hu (s : T) (σ) : Function.Injective (u s σ) :=
    Subtype.val_injective.comp ((e s).injective.comp σ.injective)
  have him (s : T) (σ) : univ.image (u s σ) = s.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact (e s (σ i)).property
    · intro hz
      obtain ⟨i, hi⟩ := (σ.trans (e s)).surjective ⟨z, hz⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  let f (x : Equiv.Perm (Fin n) × ↥T) := appendOne (u x.2 x.1)
  have hinj : Function.Injective f := by
    rintro ⟨σ, s⟩ ⟨τ, t⟩ he
    have heq : u s σ = u t τ := by
      funext i
      simpa only [f, appendOne, Fin.snoc_castSucc] using congrFun he i.castSucc
    have hst : s = t := Subtype.ext (by rw [← him s σ, ← him t τ, heq])
    subst t
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      exact (e s).injective (Subtype.ext (congrFun heq i))
    rw [hστ]
  refine ⟨univ.image f, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨σ,s⟩, _, rfl⟩ := mem_image.mp hz
    exact append_distinct hh (ht _ s.property) _ (hu s σ) (him s σ)
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_coe]

end Unity.HeightLower
end
