module

public import UnityRelations.MarkedDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact counting polynomials for the choices of rows and of a marked root. -/
noncomputable section
namespace Unity.Marked

open Polynomial Finset
open scoped Classical

variable {n d : ℕ}

abbrev Point := Σ _ : Multiset ℂ, ℂ
abbrev Config (d : ℕ) := Point × (Fin d → Multiset ℂ)

def marks (A : Finset (Multiset ℂ)) : Finset Point :=
  A.sigma fun s => s.toFinset

/-- The marked first row is from A and each of the other d rows is from B. -/
def choices (A B : Finset (Multiset ℂ)) (d : ℕ) : Finset (Config d) :=
  marks A ×ˢ Fintype.piFinset (fun _ : Fin d => B)

def score (c : Config d) : Polynomial ℚ :=
  X ^ (c.1.1.card - 1 + ∑ i, (c.2 i).card)

theorem mem_choices {A B : Finset (Multiset ℂ)} {c : Config d} :
    c ∈ choices A B d ↔ (c.1.1 ∈ A ∧ c.1.2 ∈ c.1.1) ∧ ∀ i, c.2 i ∈ B := by
  simp only [choices, marks, mem_product, mem_sigma, Multiset.mem_toFinset,
    Fintype.mem_piFinset]

theorem choices_mono {A B A' B' : Finset (Multiset ℂ)} (h : A ⊆ A') (k : B ⊆ B') :
    choices A B d ⊆ choices A' B' d := by
  intro c hc
  obtain ⟨⟨hs, hu⟩, ht⟩ := mem_choices.mp hc
  exact mem_choices.mpr ⟨⟨h hs, hu⟩, fun i => k (ht i)⟩

theorem sum_marks {A : Finset (Multiset ℂ)} (h : ∀ s ∈ A, s.Nodup) :
    ∑ a ∈ marks A, (X : Polynomial ℚ) ^ (a.1.card - 1) = derivative (weight A) := by
  rw [marks, sum_sigma, weight, derivative_sum]
  refine sum_congr rfl ?_
  intro s hs
  change (∑ _ ∈ s.toFinset, (X : Polynomial ℚ) ^ (s.card - 1)) = _
  rw [sum_const, Multiset.toFinset_card_of_nodup (h s hs), nsmul_eq_mul, derivative_X_pow]
  simp

theorem sum_choices {A B : Finset (Multiset ℂ)} (h : ∀ s ∈ A, s.Nodup) :
    ∑ c ∈ choices A B d, score c = derivative (weight A) * weight B ^ d := by
  rw [← sum_marks h, choices, sum_product, sum_mul]
  refine sum_congr rfl ?_
  intro m _
  rw [weight, sum_pow', Finset.mul_sum]
  refine sum_congr rfl ?_
  intro t _
  simp only [score, pow_add, Finset.prod_pow_eq_pow_sum]

def ordinary (A : Finset (Multiset ℂ)) (d : ℕ) : Finset (Config d) :=
  choices A A d \ choices A (A.erase {1}) d

theorem mem_ordinary {A : Finset (Multiset ℂ)} {c : Config d} :
    c ∈ ordinary A d ↔ c ∈ choices A A d ∧ ∃ i, c.2 i = {1} := by
  rw [ordinary, mem_sdiff]
  refine and_congr_right fun hc => ?_
  obtain ⟨ha, ht⟩ := mem_choices.mp hc
  constructor
  · intro h
    by_contra he
    exact h (mem_choices.mpr ⟨ha, fun i => mem_erase.mpr
      ⟨fun hi => he ⟨i, hi⟩, ht i⟩⟩)
  · rintro ⟨i, hi⟩ h
    exact (mem_erase.mp ((mem_choices.mp h).2 i)).1 hi

theorem sum_ordinary (F : Family n) (d : ℕ) :
    ∑ c ∈ ordinary F.words d, score c =
      derivative (poly F) * (poly F ^ d - (poly F - X) ^ d) := by
  have hnd : ∀ s ∈ F.words, s.Nodup := fun s hs => (F.good s hs).2.2.2
  have he : weight (F.words.erase {1}) = weight F.words - X := by
    unfold weight
    rw [sum_erase_eq_sub F.single]
    simp
  rw [ordinary, sum_sdiff_eq_sub (choices_mono (Subset.refl _) (erase_subset _ _)),
    sum_choices hnd, sum_choices hnd, he, ← mul_sub, poly]

/-- At least one row must be the prescribed pair. The first row may serve. -/
def withPair (A : Finset (Multiset ℂ)) (s : Multiset ℂ) : Finset (Config 6) :=
  choices A A 6 \ choices (A.erase s) (A.erase s) 6

theorem mem_withPair {A : Finset (Multiset ℂ)} {s : Multiset ℂ} {c : Config 6} :
    c ∈ withPair A s ↔ c ∈ choices A A 6 ∧ (c.1.1 = s ∨ ∃ i, c.2 i = s) := by
  rw [withPair, mem_sdiff]
  refine and_congr_right fun hc => ?_
  obtain ⟨⟨ha, hu⟩, ht⟩ := mem_choices.mp hc
  constructor
  · intro h
    by_contra he
    exact h (mem_choices.mpr ⟨⟨mem_erase.mpr ⟨fun hi => he (.inl hi), ha⟩, hu⟩,
      fun i => mem_erase.mpr ⟨fun hi => he (.inr ⟨i, hi⟩), ht i⟩⟩)
  · intro he h
    obtain ⟨⟨ha', _⟩, ht'⟩ := mem_choices.mp h
    rcases he with he | ⟨i, he⟩
    · exact (mem_erase.mp ha').1 he
    · exact (mem_erase.mp (ht' i)).1 he

theorem withPair_mono {A B : Finset (Multiset ℂ)} {s : Multiset ℂ} (h : A ⊆ B) :
    withPair A s ⊆ withPair B s := by
  intro c hc
  obtain ⟨h1, h2⟩ := mem_withPair.mp hc
  exact mem_withPair.mpr ⟨choices_mono h h h1, h2⟩

def extraChoices (E : Extra n) : Finset (Config 6) :=
  withPair E.words E.pair \ withPair (blocked E.words) E.pair

theorem mem_extra {E : Extra n} {c : Config 6} :
    c ∈ extraChoices E ↔ c ∈ choices E.words E.words 6 ∧
      (c.1.1 = E.pair ∨ ∃ i, c.2 i = E.pair) ∧
      (¬hasOne c.1.1 ∨ ∃ i, ¬hasOne (c.2 i)) := by
  rw [extraChoices, mem_sdiff, mem_withPair, and_assoc]
  refine and_congr_right fun hc => and_congr_right fun hp => ?_
  obtain ⟨⟨ha, hu⟩, ht⟩ := mem_choices.mp hc
  constructor
  · intro h
    by_contra! he
    apply h
    exact mem_withPair.mpr ⟨mem_choices.mpr
      ⟨⟨mem_filter.mpr ⟨ha, he.1⟩, hu⟩, fun i => mem_filter.mpr ⟨ht i, he.2 i⟩⟩, hp⟩
  · intro he h
    obtain ⟨⟨ha', _⟩, ht'⟩ := mem_choices.mp (mem_withPair.mp h).1
    rcases he with he | ⟨i, he⟩
    · exact he (mem_filter.mp ha').2
    · exact he (mem_filter.mp (ht' i)).2

theorem pair_hasOne (E : Extra n) : hasOne E.pair := by
  obtain ⟨z, hz⟩ := E.pair_shape
  refine ⟨{1}, ?_, by simp⟩
  rw [hz, Multiset.singleton_le]
  simp

theorem sum_withPair {A : Finset (Multiset ℂ)} {s : Multiset ℂ} (hs : s ∈ A)
    (hc : s.card = 2) (hnd : ∀ a ∈ A, a.Nodup) :
    ∑ c ∈ withPair A s, score c =
      derivative (weight A) * weight A ^ 6 -
      derivative (weight A - X ^ 2) * (weight A - X ^ 2) ^ 6 := by
  have he : weight (A.erase s) = weight A - X ^ 2 := by
    unfold weight
    rw [sum_erase_eq_sub hs, hc]
  have hnd' : ∀ a ∈ A.erase s, a.Nodup := fun a ha => hnd a (erase_subset _ _ ha)
  rw [withPair, sum_sdiff_eq_sub (choices_mono (erase_subset _ _) (erase_subset _ _)),
    sum_choices hnd, sum_choices hnd', he]

theorem sum_extra (E : Extra n) :
    ∑ c ∈ extraChoices E, score c = bonus (weight E.words) (weight (blocked E.words)) := by
  have hnd : ∀ s ∈ E.words, s.Nodup := fun s hs => (E.good s hs).2.2.2
  have hsub : blocked E.words ⊆ E.words := filter_subset _ _
  have hpair : E.pair ∈ blocked E.words := mem_filter.mpr ⟨E.pair_mem, pair_hasOne E⟩
  have hcard : E.pair.card = 2 := by
    obtain ⟨z, hz⟩ := E.pair_shape
    simp [hz]
  rw [extraChoices, sum_sdiff_eq_sub (withPair_mono hsub),
    sum_withPair E.pair_mem hcard hnd, sum_withPair hpair hcard (fun a ha => hnd a (hsub ha))]
  have hder (P : Polynomial ℚ) :
      C (1 / 7 : ℚ) * derivative (P ^ 7) = derivative P * P ^ 6 := by
    rw [derivative_pow, ← mul_assoc, ← mul_assoc, ← map_mul]
    norm_num
    exact mul_comm _ _
  have alg (a b c d : Polynomial ℚ) : a - b - (c - d) = a - b - c + d := by ring
  conv_rhs =>
    rw [bonus, map_add, map_sub, map_sub, mul_add, mul_sub, mul_sub,
      hder, hder, hder, hder]
  exact alg _ _ _ _

end Unity.Marked
end
