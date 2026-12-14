module

public import UnityRelations.GrowthSubstitution
public import UnityRelations.GrowthLimits

/-!
## From actual unit words to the growth limits

Substitution has two uses. Choosing pools of prescribed lengths gives
all sufficiently large output lengths. A common finite pool of varying
lengths bounds powers of its generating polynomial by finite sections of
the full series. All the inequalities in this file are unconditional.
-/

@[expose] public section
noncomputable section
namespace Unity.Growth

open Unity.RootColour Unity.Words Unity.CyclotomicSlice Unity.GrowthDirections
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Subfield ℂ} {a : ι → ℂ}

theorem finite_ground (A : Finset (Multiset ℂ))
    (hA : ∀ s ∈ A, ∀ z ∈ s, IsRoot z) :
    ∃ m : ℕ, 0 < m ∧ ∀ s ∈ A, ∀ z ∈ s, z ∈ B m := by
  have hr : ∀ z ∈ ∑ s ∈ A, s, IsRoot z := by
    intro z hz
    obtain ⟨s, hs, he⟩ := Multiset.mem_sum.mp hz
    exact hA s hs _ he
  obtain ⟨m, hm, he⟩ := common_order hr
  refine ⟨m, hm, fun s hs z hz => ?_⟩
  exact mem_B hm ⟨z, he z (Multiset.mem_sum.mpr ⟨s, hs, hz⟩)⟩

private theorem pool_inj [DecidableEq ι] (ha : LinearIndependent K a)
    {A : ι → Finset (Multiset ℂ)} (hg : ∀ i, ∀ s ∈ A i, Admissible K s) :
    Set.InjOn (splice a) (Fintype.piFinset A) := by
  intro s hs t ht
  exact splice_inj ha (fun i => hg i _ (Fintype.mem_piFinset.mp hs i))
    (fun i => hg i _ (Fintype.mem_piFinset.mp ht i))

theorem pools_le (w : Bool) (ha : LinearIndependent K a) (har : ∀ i, IsRoot (a i))
    (hsum : ∑ i, a i = 1) (A : ι → Finset (Multiset ℂ)) (n : ι → ℕ)
    (hg : ∀ i, ∀ s ∈ A i, Admissible K s ∧ s.card = n i) :
    (∏ i, ∑ s ∈ A i, coeff w s) ≤ count w (∑ i, n i) := by
  classical
  rw [Finset.prod_univ_sum A (fun _ => coeff w)]
  have had : ∀ i, ∀ s ∈ A i, Admissible K s := fun i s h => (hg i s h).1
  refine Finset.sum_le_sum_of_injOn (splice a) (pool_inj ha had) ?_ ?_
    (fun s _ _ => (coeff_pos w s).le)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have h := fun i => hg i _ (Fintype.mem_piFinset.mp hs i)
    have he : (∑ i, (s i).card) = ∑ i, n i := Finset.sum_congr rfl fun i _ => (h i).2
    rw [← he]
    exact splice_mem ha har hsum fun i => (h i).1
  · intro s hs
    exact (coeff_splice w ha (fun i => had i _ (Fintype.mem_piFinset.mp hs i))).symm.le

private theorem unit_admissible (K : Subfield ℂ) : Admissible K {1} := by
  constructor
  · intro z hz
    rw [Multiset.mem_singleton.mp hz]
    exact ⟨1, by decide, one_pow _⟩
  · intro z hz
    rw [Multiset.mem_singleton.mp hz]
    exact K.one_mem
  · simp
  · intro s hs hn
    rcases Multiset.le_singleton.mp hs with h | h
    · exact (hn h).elim
    · simp [h]

theorem pair_word : ∃ s ∈ words 2, ∀ w, coeff w s = 1 := by
  obtain ⟨a, hr, hu, hi⟩ := exists_pair
  let s : Fin 2 → Multiset ℂ := fun _ => {1}
  have hg : ∀ i, Admissible (B 1) (s i) := fun _ => unit_admissible _
  have hm := splice_mem hi hr hu hg
  have he : (∑ i, (s i).card) = 2 := by simp [s]
  rw [he] at hm
  refine ⟨splice a s, hm, fun w => ?_⟩
  rw [coeff_splice w hi hg]
  exact Finset.prod_eq_one fun _ _ => coeff_nodup _ (Multiset.nodup_singleton _)

theorem direction_packing (w : Bool) : DirectionPacking (count w) := by
  intro d hd
  obtain ⟨v, hv, hvw⟩ := pair_word
  obtain ⟨k, hk, hK⟩ := finite_ground (insert v (words d)) (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact (mem_words.mp hv).2.1
    · exact (mem_words.mp h).2.1)
  have hV : Admissible (B k) v :=
    ⟨(mem_words.mp hv).2.1, hK _ (Finset.mem_insert_self ..), (mem_words.mp hv).2.2.1,
      (mem_words.mp hv).2.2.2⟩
  obtain ⟨C, M, hCM⟩ := exists_directions hk
  refine ⟨C, M, fun m hM => ?_⟩
  obtain ⟨m', hlo, hhi, a, hr, he, hi⟩ := hCM m hM
  refine ⟨m', hlo, hhi, fun l b hl => ?_⟩
  let I := Fin l ⊕ Fin b ⊕ Fin (m' - (l+b))
  let e : I ≃ Fin m' := Fintype.equivOfCardEq (by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    omega)
  let A : I → Finset (Multiset ℂ) :=
    Sum.elim (fun _ => words d) (Sum.elim (fun _ => {v}) (fun _ => {{1}}))
  let len : I → ℕ := Sum.elim (fun _ => d) (Sum.elim (fun _ => 2) (fun _ => 1))
  have hg : ∀ i, ∀ s ∈ A i, Admissible (B k) s ∧ s.card = len i := by
    rintro (i | (i | i)) s hs
    · have h : s ∈ words d := hs
      obtain ⟨hc, hrt, hsum, hfree⟩ := mem_words.mp h
      exact ⟨⟨hrt, hK _ (Finset.mem_insert_of_mem h), hsum, hfree⟩, hc⟩
    · have h : s = v := Finset.mem_singleton.mp hs
      subst s
      exact ⟨hV, (mem_words.mp hv).1⟩
    · have h : s = ({1} : Multiset ℂ) := Finset.mem_singleton.mp hs
      subst s
      exact ⟨unit_admissible _, Multiset.card_singleton _⟩
  have bound := pools_le w (hi.comp e e.injective) (fun i => hr (e i))
    ((e.sum_comp a).trans he) A len hg
  have weight : (∏ i, ∑ s ∈ A i, coeff w s) = count w d ^ l := by
    simp [I, A, Fintype.prod_sum_type, hvw, count]
  have size : (∑ i, len i) = m' + (d-1)*l + b := by
    simp only [I, len, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have e₁ : l*d = (d-1)*l + l := by
      rw [mul_comm l, ← Nat.succ_mul, show (d-1).succ = d by omega]
    omega
  rw [weight, size] at bound
  exact bound

/-- A finite collection of genuine words, counted with the chosen weights. -/
def seriesPart (w : Bool) (A : Finset (Multiset ℂ)) (x : ℝ) : ℝ :=
  ∑ s ∈ A, coeff w s * x ^ s.card

theorem seriesPart_continuous (w : Bool) (A : Finset (Multiset ℂ)) :
    Continuous (seriesPart w A) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)

theorem section_eq (w : Bool) (L : Finset ℕ) (x : ℝ) :
    seriesPart w (L.biUnion words) x = ∑ n ∈ L, count w n * x ^ n := by
  have hd : (L : Set ℕ).PairwiseDisjoint words := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun s hi hj =>
      h ((mem_words.mp hi).1.symm.trans (mem_words.mp hj).1)
  rw [seriesPart, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s hs => by rw [(mem_words.mp hs).1]

theorem power_dom (w : Bool) (A : Finset (Multiset ℂ))
    (hA : ∀ s ∈ A, s ∈ words s.card) :
    FinitePowerDominated (count w) (seriesPart w A) := by
  classical
  obtain ⟨k, hk, hK⟩ := finite_ground A fun s hs => (mem_words.mp (hA s hs)).2.1
  have hg : ∀ s ∈ A, Admissible (B k) s := by
    intro s hs
    obtain ⟨_, hr, hsum, hf⟩ := mem_words.mp (hA s hs)
    exact ⟨hr, hK s hs, hsum, hf⟩
  obtain ⟨C, M, hCM⟩ := exists_directions hk
  intro x hx N
  obtain ⟨p, hp, _, a, hr, hu, hi⟩ := hCM (max M N) (le_max_left ..)
  let S : Finset (Fin p → Multiset ℂ) := Fintype.piFinset (fun _ => A)
  let L : Finset ℕ := S.image (fun s => (splice a s).card)
  have had : ∀ s ∈ S, ∀ i, Admissible (B k) (s i) :=
    fun _ hs i => hg _ (Fintype.mem_piFinset.mp hs i)
  have hm : ∀ s ∈ S, splice a s ∈ words (splice a s).card := by
    intro s hs
    rw [card_splice]
    exact splice_mem hi hr hu (had s hs)
  refine ⟨p, le_trans (le_max_right ..) hp, L, ?_, ?_⟩
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    have h := (mem_words.mp (hm s hs)).2.2.1
    exact Multiset.card_pos.mpr (fun e => by simp [e] at h)
  · rw [← section_eq]
    have pow_prod : (seriesPart w A x) ^ p =
        ∏ _i : Fin p, ∑ s ∈ A, coeff w s * x ^ s.card := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, seriesPart]
    rw [pow_prod, Finset.prod_univ_sum (fun _ : Fin p => A)
      (fun _ s => coeff w s * x ^ s.card)]
    unfold seriesPart
    refine Finset.sum_le_sum_of_injOn (splice a)
      (pool_inj hi (A := fun _ => A) (fun _ => hg)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_biUnion.mpr ⟨(splice a s).card, Finset.mem_image.mpr ⟨s, hs, rfl⟩, hm s hs⟩
    · intro s hs
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, coeff_splice w hi (had s hs),
        card_splice]
    · exact fun t _ _ => mul_nonneg (coeff_pos w t).le (pow_nonneg hx.le _)

theorem section_power_dom (w : Bool) (L : Finset ℕ) :
    FinitePowerDominated (count w) (fun x => ∑ n ∈ L, count w n * x ^ n) := by
  simp_rw [← section_eq]
  apply power_dom
  intro s hs
  obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp hs
  rw [(mem_words.mp hn).1]
  exact hn

end Unity.Growth
