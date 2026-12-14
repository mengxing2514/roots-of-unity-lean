module

public import UnityRelations.WeightedFieldConductor
public import UnityRelations.RootScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Multiset.Powerset

/-!
From the uniform odd squarefree model to the two assertions on fixed coefficients.

The coefficient condition uses the union of the rational cyclotomic fields in
the complex numbers. The proof works with an arbitrary finite family, taking
one common order for all its entries. In the ordered case each position is a
distinct type, even when several coefficients agree.
-/

@[expose] public section
noncomputable section
namespace Unity.WeightedField

open Unity.FieldAxes Unity.CyclotomicSlice Unity.RootColour Unity.Words
open scoped Classical

/-- The cyclotomic description of the maximal abelian extension of the rationals. -/
def cyclotomicUnion : Set ℂ := {z | ∃ n : ℕ, 0 < n ∧ z ∈ F n}

theorem conductor_iff (E : IntermediateField ℚ ℂ) (c : ℕ) :
    (∀ M : ℕ, 0 < M → E ⊓ F M ≤ F c) ↔ (E : Set ℂ) ∩ cyclotomicUnion ⊆ (F c : Set ℂ) := by
  constructor
  · rintro h z ⟨hz, M, hM, hF⟩
    exact h M hM (IntermediateField.mem_inf.mpr ⟨hz, hF⟩)
  · intro h M hM z hz
    exact h ⟨(IntermediateField.mem_inf.mp hz).1, M, hM, (IntermediateField.mem_inf.mp hz).2⟩

/-- Single length extraction after choosing a common multiple of the orders
of all roots occurring in a finite family. -/
theorem OddModel.finset_card {C : ℕ} (hmodel : OddModel C) (hC : 0 < C)
    {E : IntermediateField ℚ ℂ} {c : ℕ} (hc : 0 < c) (he : Even c)
    (hE : ∀ M : ℕ, 0 < M → E ⊓ F M ≤ F c)
    {ι : Type} [Fintype ι] [Nonempty ι] {a : ι → ℂ}
    (ha : ∀ i, a i ∈ E) (ha0 : ∀ i, a i ≠ 0) {n : ℕ} {β : ℂ} (A : Finset (Word ι))
    (hA : ∀ s ∈ A, s.card = n ∧ (∀ q ∈ s, IsRoot q.2) ∧
      (values a s).sum = β ∧ Free (values a s)) :
    A.card ≤ (C * c * Fintype.card ι) ^ n := by
  let zs : Multiset ℂ := ∑ s ∈ A, s.map Prod.snd
  have hz : ∀ z ∈ zs, IsRoot z := by
    intro z h
    obtain ⟨s, hs, hsz⟩ := Multiset.mem_sum.mp h
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hsz
    exact (hA s hs).2.1 q hq
  obtain ⟨m, hm, hr⟩ := common_order hz
  have hg : ∀ s ∈ A, Good (c * m) a β s := by
    intro s hs
    refine ⟨?_, (hA s hs).2.2⟩
    intro q hq
    have hqm : q.2 ∈ zs := Multiset.mem_sum.mpr ⟨s, hs, Multiset.mem_map.mpr ⟨q, hq, rfl⟩⟩
    rw [Nat.mul_comm c m, pow_mul, hr _ hqm, one_pow]
  have hu := hmodel.level hc he ha ha0 hm (hE _ (Nat.mul_pos hc hm)) β A hg
  let d := C * c * Fintype.card ι
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hC hc) Fintype.card_pos
  have hmass : (A.card : ℝ) * ((d : ℝ) ^ n)⁻¹ ≤ 1 := by
    calc
      _ = ∑ _s ∈ A, ((d : ℝ) ^ n)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s ∈ A, ((C : ℝ) * c * Fintype.card ι)⁻¹ ^ s.card := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(hA s hs).1, inv_pow]
        simp only [d, Nat.cast_mul]
      _ ≤ 1 := hu
  rw [mul_inv_le_iff₀ (by positivity), one_mul] at hmass
  change A.card ≤ d ^ n
  exact_mod_cast hmass

private theorem finite_of_encoding {α : Type} {ι : Type} [Fintype ι] [Nonempty ι]
    {C : ℕ} (hmodel : OddModel C) (hC : 0 < C)
    {E : IntermediateField ℚ ℂ} {c : ℕ} (hc : 0 < c) (he : Even c)
    (hE : ∀ M : ℕ, 0 < M → E ⊓ F M ≤ F c)
    {a : ι → ℂ} (ha : ∀ i, a i ∈ E) (ha0 : ∀ i, a i ≠ 0)
    {n : ℕ} {β : ℂ} (S : Set α) (encode : α → Word ι) (hinj : Function.Injective encode)
    (h : ∀ x ∈ S, (encode x).card = n ∧ (∀ q ∈ encode x, IsRoot q.2) ∧
      (values a (encode x)).sum = β ∧ Free (values a (encode x))) :
    S.Finite ∧ S.ncard ≤ (C * c * Fintype.card ι) ^ n := by
  have hfinset (T : Finset α) (hT : (T : Set α) ⊆ S) :
      T.card ≤ (C * c * Fintype.card ι) ^ n := by
    rw [← Finset.card_image_of_injective T hinj]
    apply hmodel.finset_card hC hc he hE ha ha0 (β := β)
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact h x (hT hx)
  have hs : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, ht⟩ := Set.Infinite.exists_subset_card_eq hinf
      ((C * c * Fintype.card ι) ^ n + 1)
    exact Nat.not_succ_le_self _ (ht ▸ hfinset T hT)
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hs]
  exact hfinset _ (fun _ hx => hs.mem_toFinset.mp hx)

/-- One type, with level two for the rational coefficient one, counts
unordered multisets with arbitrary prescribed target. -/
theorem OddModel.countBound {C : ℕ} (hmodel : OddModel C) (hC : 0 < C) :
    RootColour.CountBound (2 * C) := by
  intro β n
  let a : Unit → ℂ := fun _ => 1
  let f (z : ℂ) : Unit × ℂ := ((), z)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have he : ∀ M : ℕ, 0 < M → (⊥ : IntermediateField ℚ ℂ) ⊓ F M ≤ F 2 :=
    fun _ _ => inf_le_left.trans bot_le
  have ha : ∀ i, a i ∈ (⊥ : IntermediateField ℚ ℂ) := fun _ => one_mem _
  have ha0 : ∀ i, a i ≠ 0 := fun _ => one_ne_zero
  have hg (s : Multiset ℂ) (hs : s ∈ sumFibre β n) :
      (s.map f).card = n ∧ (∀ q ∈ s.map f, IsRoot q.2) ∧
        (values a (s.map f)).sum = β ∧ Free (values a (s.map f)) := by
    have hval : values a (s.map f) = s := by
      unfold values
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl (fun z _ => one_mul z)).trans (Multiset.map_id' _)
    rw [hval, Multiset.card_map]
    refine ⟨hs.1, ?_, hs.2.2⟩
    intro q hq
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hq
    exact hs.2.1 z hz
  simpa only [Fintype.card_unit, mul_one, Nat.mul_comm C 2] using
    (finite_of_encoding hmodel hC (by decide : 0 < 2) even_two he ha ha0
      (sumFibre β n) (Multiset.map f) (Multiset.map_injective hf) hg)

/-- The ordered solutions with prescribed nonzero coefficients and arbitrary
target. The subsum condition includes the whole tuple. -/
def orderedFibre {n : ℕ} (a : Fin n → ℂ) (β : ℂ) : Set (Fin n → ℂ) :=
  {z | (∀ i, IsRoot (z i)) ∧ (∑ i, a i * z i) = β ∧
    ∀ I : Finset (Fin n), I.Nonempty → (∑ i ∈ I, a i * z i) ≠ 0}

private def tag {n : ℕ} (z : Fin n → ℂ) : Word (Fin n) :=
  Finset.univ.val.map (fun i => (i, z i))

private theorem tag_injective (n : ℕ) : Function.Injective (@tag n) := by
  intro z w he
  funext i
  have h : (i, z i) ∈ tag w := by
    rw [← he]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp h
  obtain ⟨rfl, hz⟩ := Prod.mk.inj hj
  exact hz.symm

private theorem free_of_subsums {n : ℕ} (f : Fin n → ℂ)
    (hf : ∀ I : Finset (Fin n), I.Nonempty → (∑ i ∈ I, f i) ≠ 0) :
    Free (Finset.univ.val.map f) := by
  intro t ht ht0 he
  have hmem := Multiset.mem_powersetCard.mpr (And.intro ht (rfl : t.card = t.card))
  rw [Multiset.powersetCard_map] at hmem
  obtain ⟨u, hu, hut⟩ := Multiset.mem_map.mp hmem
  obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.mp hu
  let I : Finset (Fin n) := ⟨u, Multiset.nodup_of_le hle Finset.univ.nodup⟩
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < u.card
    rw [hc]
    exact Multiset.card_pos.mpr ht0
  apply hf I hI
  change (u.map f).sum = 0
  rw [hut, he]

private theorem pow_le_factorial (n : ℕ) : n ^ n ≤ n.factorial * 3 ^ n := by
  have hp : 0 < (n.factorial : ℝ) := by positivity
  have h1 := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp n (by positivity) n)
  have h2 : Real.exp n ≤ (3 : ℝ) ^ n := by
    have h3 := Real.exp_nat_mul 1 n
    rw [mul_one] at h3
    rw [h3]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  have hh : (n : ℝ) ^ n ≤ (n.factorial : ℝ) * (3 : ℝ) ^ n := by
    rw [mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hp.le)
  exact_mod_cast hh

/-- Distinct labels for the positions recover the full ordered tuple. -/
theorem OddModel.fixed {C : ℕ} (hmodel : OddModel C) (hC : 0 < C)
    {E : IntermediateField ℚ ℂ} {c : ℕ} (hc : 0 < c) (he : Even c)
    (hE : ∀ M : ℕ, 0 < M → E ⊓ F M ≤ F c)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (ha : ∀ i, a i ∈ E) (ha0 : ∀ i, a i ≠ 0) (β : ℂ) :
    (orderedFibre a β).Finite ∧
      (orderedFibre a β).ncard ≤ n.factorial * (3 * C * c) ^ n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hg (z : Fin n → ℂ) (hz : z ∈ orderedFibre a β) :
      (tag z).card = n ∧ (∀ q ∈ tag z, IsRoot q.2) ∧
        (values a (tag z)).sum = β ∧ Free (values a (tag z)) := by
    have hv : values a (tag z) = Finset.univ.val.map (fun i => a i * z i) := by
      unfold values tag
      rw [Multiset.map_map]
      rfl
    rw [hv]
    refine ⟨?_, ?_, hz.2.1, free_of_subsums _ hz.2.2⟩
    · rw [tag, Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
    · intro q hq
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hq
      exact hz.1 i
  obtain ⟨hfin, hcard⟩ := finite_of_encoding hmodel hC hc he hE ha ha0
    (orderedFibre a β) tag (tag_injective n) hg
  refine ⟨hfin, hcard.trans ?_⟩
  rw [Fintype.card_fin, mul_pow]
  calc
    _ ≤ (C * c) ^ n * (n.factorial * 3 ^ n) := Nat.mul_le_mul_left _ (pow_le_factorial n)
    _ = n.factorial * (3 * C * c) ^ n := by
      rw [mul_assoc 3 C c, mul_pow 3]
      ac_rfl

/-- The fixed coefficient assertion, with one constant uniform in the field,
its conductor, the target and the prescribed list of coefficients. -/
def FixedBound (D : ℕ) : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) (c : ℕ), 0 < c → Even c →
    (E : Set ℂ) ∩ cyclotomicUnion ⊆ (F c : Set ℂ) →
    ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → ℂ), (∀ i, a i ∈ E) → (∀ i, a i ≠ 0) →
      ∀ β : ℂ, (orderedFibre a β).Finite ∧
        (orderedFibre a β).ncard ≤ n.factorial * (D * c) ^ n

/-- Both conclusions of Theorem 1.1 follow from the uniform odd squarefree model. -/
theorem fixed_of_odd_model (h : ∃ C : ℕ, 0 < C ∧ OddModel C) :
    ∃ D : ℕ, RootColour.CountBound D ∧ FixedBound D := by
  obtain ⟨C, hC, hmodel⟩ := h
  refine ⟨3 * C, ?_, ?_⟩
  · intro β n
    obtain ⟨hf, hcard⟩ := hmodel.countBound hC β n
    exact ⟨hf, hcard.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right C (by decide)) n)⟩
  · intro E c hc he hE n hn a ha ha0 β
    exact hmodel.fixed hC hc he ((conductor_iff E c).mpr hE) hn a ha ha0 β

end Unity.WeightedField
