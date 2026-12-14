import UniformCount.DenseExtractSupport

/-!
# A weight bound for sparse integer representations

We charge 1/256 per positive coordinate and 15/16 per unit of multiplicity.
The mass of all multiplicities at a fixed coordinate is at most 17/16.
-/

noncomputable section
namespace UniformCount.Dense

open scoped Classical
open Finset Real

def multiplicityWeight (r : ℕ) : ℝ :=
  (1 / 256 : ℝ) ^ (if 0 < r then 1 else 0 : ℕ) * (15 / 16 : ℝ) ^ r

lemma multiplicityWeight_pos (r : ℕ) : 0 < multiplicityWeight r := by
  unfold multiplicityWeight
  positivity

lemma sum_multiplicityWeight (n : ℕ) :
    ∑ r ∈ range (n+1), multiplicityWeight r ≤ (17 / 16 : ℝ) := by
  have hg : ∑ r ∈ range (n+1), (15 / 16 : ℝ)^r ≤ 16 := by
    linarith only [geom_sum_mul (15 / 16 : ℝ) (n+1),
      pow_nonneg (show (0 : ℝ) ≤ 15 / 16 by norm_num) (n+1)]
  calc
    _ ≤ ∑ r ∈ range (n+1), ((if r = 0 then (1 : ℝ) else 0) +
        (1 / 256 : ℝ) * (15 / 16 : ℝ)^r) := by
      apply sum_le_sum
      intro r _
      rcases r with _ | r
      · norm_num [multiplicityWeight]
      · simp [multiplicityWeight]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hzero : ∑ r ∈ range (n+1), (if r = 0 then (1 : ℝ) else 0) = 1 := by simp
      linarith only [hg, hzero]

variable {ι : Type} [Fintype ι]

def codeMass (x : ι → ℕ) : ℝ := ∏ i, multiplicityWeight (x i)

lemma codeMass_pos (x : ι → ℕ) : 0 < codeMass x :=
  prod_pos fun i _ => multiplicityWeight_pos (x i)

lemma codeMass_eq (x : ι → ℕ) :
    codeMass x = (1 / 256 : ℝ) ^ (positiveSupport x).card * (15 / 16 : ℝ) ^ (∑ i, x i) := by
  unfold codeMass multiplicityWeight
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  simp only [positiveSupport, card_filter]

def codeBox (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ : ι => range (n+1)

def sparseCodes (ι : Type) [Fintype ι] (n s : ℕ) : Finset (ι → ℕ) :=
  (codeBox ι n).filter fun x => (∑ i, x i) ≤ n ∧ (positiveSupport x).card ≤ s

lemma total_codeMass (ι : Type) [Fintype ι] (n : ℕ) :
    ∑ x ∈ codeBox ι n, codeMass x ≤ (17 / 16 : ℝ) ^ Fintype.card ι := by
  unfold codeBox codeMass
  rw [← Finset.prod_univ_sum (κ := fun _ : ι => ℕ)
    (fun _ => range (n+1)) (fun _ r => multiplicityWeight r), prod_const, card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun r _ => (multiplicityWeight_pos r).le)
    (sum_multiplicityWeight n) _

lemma sparse_mass_lower {x : ι → ℕ} {n s : ℕ} (hx : x ∈ sparseCodes ι n s) :
    (1 / 256 : ℝ)^s * (15 / 16 : ℝ)^n ≤ codeMass x := by
  obtain ⟨ht, hs⟩ := (mem_filter.mp hx).2
  rw [codeMass_eq]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (by positivity) (by positivity)

lemma sparse_count (ι : Type) [Fintype ι] (n s : ℕ) :
    ((sparseCodes ι n s).card : ℝ) * ((1 / 256 : ℝ)^s * (15 / 16 : ℝ)^n) ≤
      (17 / 16 : ℝ) ^ Fintype.card ι := by
  calc
    _ ≤ ∑ x ∈ sparseCodes ι n s, codeMass x := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun _ hx => sparse_mass_lower hx
    _ ≤ ∑ x ∈ codeBox ι n, codeMass x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => (codeMass_pos x).le
    _ ≤ _ := total_codeMass ι n

/-- A cardinality bound for the distinct binary sums. The representatives
need not be chosen uniformly, since only inclusion of the images is used. -/
theorem image_mass_bound (v : ι → ℂ) (s : ℕ)
    (hs : ∀ S : Finset ι, IndependentSums S v → S.card ≤ s) :
    ((univ.image (evalBits v)).card : ℝ) *
      ((1 / 256 : ℝ)^s * (15 / 16 : ℝ)^Fintype.card ι) ≤
      (17 / 16 : ℝ)^Fintype.card ι := by
  have hsub : univ.image (evalBits v) ⊆
      (sparseCodes ι (Fintype.card ι) s).image (evalNat v) := by
    intro t ht
    obtain ⟨b, _, rfl⟩ := mem_image.mp ht
    obtain ⟨x, hx, hsum, hind⟩ := independent_representation v b
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨?_, hsum, hs _ hind⟩, hx⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi : x i ≤ ∑ l, x l := single_le_sum (fun l _ => Nat.zero_le (x l)) (mem_univ i)
    exact mem_range.mpr (Nat.lt_succ_of_le (hi.trans hsum))
  have hcard := (card_le_card hsub).trans card_image_le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans
    (sparse_count ι (Fintype.card ι) s)

end UniformCount.Dense
