module

public import UnityRelations.HeightUpperWords

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

variable {n d m H : ℕ} {M : Model} {e : Realisation n M} {r : ℝ}

theorem empty_cost (H : ℕ) (A : Finset (Word ℤ)) (hA : ∀ s ∈ A, Good n coeff 0 s)
    (hr : 0 ≤ r) : (∑ s ∈ A, r ^ cost H s) ≤ 1 := by
  have hsub : A ⊆ {0} := fun s hs => mem_singleton.mpr (good_zero (hA s hs))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => pow_nonneg hr _)).trans_eq
    (by simp)

/-- For a fixed first row value all remaining row sums are fixed. -/
theorem Dom.row_bound (h : Dom H e r) (hr : 0 ≤ r) (S : Slice n (d + 1))
    (v : Fin d → M.G) (x : M.G) (A : Finset (Word ℤ))
    (hon : ∀ s ∈ A, On (n * (d + 1)) s)
    (hfree : ∀ s ∈ A, Unity.Words.Free (values coeff s))
    (hd : ∀ s ∈ A, Distinct s)
    (hsum : ∀ s ∈ A, ∀ i, (values coeff (row S s i)).sum = e.emb (-x + labels v i)) :
    ∑ s ∈ A, r ^ cost H s ≤ ∏ i, M.f (x - labels v i) := by
  apply (row_mass H S A hon hr).trans
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg hr _)
  intro i _
  have heven : M.f (-x + labels v i) = M.f (x - labels v i) := by
    rw [add_comm, ← sub_eq_add_neg, ← neg_sub]
    exact Correlation.f_neg _ _ _
  rw [← heven]
  apply h
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  exact ⟨⟨row_on S s i, hsum s hs i, row_free S (hon s hs) (hfree s hs) i⟩,
    row_distinct S (hon s hs) (hd s hs) i⟩

/-- On each fibre of the common shift, multiply the row bounds and
then sum over the distinct shifts attained in the finite sample. -/
theorem Dom.total_rows (h : Dom H e r) (hr : 0 ≤ r) (S : Slice n (d + 1))
    (v : Fin d → M.G) (A : Finset (Word ℤ))
    (hon : ∀ s ∈ A, On (n * (d + 1)) s)
    (hfree : ∀ s ∈ A, Unity.Words.Free (values coeff s))
    (hd : ∀ s ∈ A, Distinct s)
    (hshift : ∀ s ∈ A, ∃ x : M.G,
      ∀ i, (values coeff (row S s i)).sum = e.emb (x + labels v i)) :
    ∑ s ∈ A, r ^ cost H s ≤ HeavyRows.R M.f v := by
  choose! x hx using hshift
  let key (s : Word ℤ) := -x s
  calc
    _ = ∑ z ∈ A.image key, ∑ s ∈ A with key s = z, r ^ cost H s :=
      (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem key) _).symm
    _ ≤ ∑ z ∈ A.image key, ∏ i, M.f (z - labels v i) := by
      apply sum_le_sum
      intro z _
      refine h.row_bound hr S v z _ (fun s hs => hon s (mem_filter.mp hs).1)
        (fun s hs => hfree s (mem_filter.mp hs).1) (fun s hs => hd s (mem_filter.mp hs).1) ?_
      intro s hs i
      obtain ⟨hsA, hkey⟩ := mem_filter.mp hs
      rw [← hkey, hx s hsA i]
      simp only [key, neg_neg]
    _ ≤ _ := (product_summable M.normal v).sum_le_tsum _
      (fun z _ => prod_nonneg fun i _ => M.normal.nonneg _)

/-- Each nonempty word pays the normalisation at least once. -/
theorem Dom.from_rows (h : Dom H e r) (hr : 0 ≤ r) (S : Slice n (d + 1))
    (e' : Realisation (n * (d + 1)) (M.step d))
    (hs : ∀ (v : Fin d → M.G) (s : Word ℤ),
      Good (n * (d + 1)) coeff (e'.emb v) s → ∃ x : M.G,
      ∀ i, (values coeff (row S s i)).sum = e.emb (x + labels v i)) :
    Dom H e' (r / (1 + moment M.f (d + 1))) := by
  let c := 1 + moment M.f (d + 1)
  have hc : 1 ≤ c := le_add_of_nonneg_right (moment_nonneg M.normal _)
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  intro v A hA
  by_cases hv : v = 0
  · subst v
    rw [(M.step d).normal.one]
    apply empty_cost H A (n := n * (d + 1)) _ (div_nonneg hr hc0.le)
    intro s hs
    simpa only [map_zero] using (hA s hs).1
  have hne : e'.emb v ≠ 0 := by
    intro he
    exact hv (e'.inj (he.trans (map_zero e'.emb).symm))
  have hpos (s : Word ℤ) (hs : s ∈ A) : 1 ≤ cost H s := by
    apply cost_pos
    intro he
    apply hne
    rw [← (hA s hs).1.2.1, he]
    simp [values]
  change (∑ s ∈ A, (r / c) ^ cost H s) ≤ (M.step d).f (show Fin d → M.G from v)
  rw [M.step_f]
  calc
    _ ≤ (∑ s ∈ A, r ^ cost H s) / c := by
      rw [sum_div]
      refine sum_le_sum fun s hmem => ?_
      rw [div_pow]
      have he : c ≤ c ^ cost H s := by
        simpa only [pow_one] using (pow_le_pow_right₀ hc (hpos s hmem))
      exact div_le_div_of_nonneg_left (pow_nonneg hr _) hc0 he
    _ ≤ _ := div_le_div_of_nonneg_right
      (h.total_rows hr S v A (fun s hmem => (hA s hmem).1.1)
        (fun s hmem => (hA s hmem).1.2.2) (fun s hmem => (hA s hmem).2)
        (fun s hmem => hs v s (hA s hmem).1)) hc0.le


theorem Dom.step (h : Dom H e r) (hr : 0 ≤ r) (S : Slice n (d + 1))
    (hn : 0 < n) (hp : (d + 1).Prime) (hnm : n * (d + 1) ∣ m) (hpn : ¬ (d + 1) ∣ n) :
    Dom H (e.step S (fresh m) hn hp hnm hpn) (r / (1 + moment M.f (d + 1))) :=
  h.from_rows hr S _ fun _ _ hs => e.exists_shift S (fresh m) hn hp hnm hpn hs

end Unity.HeightUpper.Scalar
end
