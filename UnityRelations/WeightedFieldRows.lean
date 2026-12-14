module

public import UnityRelations.WeightedFieldDefs
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity

/-! Splitting labelled words into rows and recombining their masses. -/

@[expose] public section
noncomputable section
namespace Unity.WeightedField

open Unity.FieldAxes Unity.CyclotomicSlice Unity.RootColour Unity.Words
open scoped Classical

variable {ι : Type} {n p : ℕ}

/-- On the ambient group take the row and the residual root given by the slice. -/
def address (S : Slice n p) (z : ℂ) : Fin p × R n :=
  S.e.symm (if h : z ^ (n * p) = 1 then ⟨z, h⟩ else ⟨1, one_pow _⟩)

def layer (S : Slice n p) (s : Word ι) (i : Fin p) : Word ι :=
  s.filter fun q => (address S q.2).1 = i

/-- Split a word by its prime digit, retaining the type and the remaining root. -/
def row (S : Slice n p) (s : Word ι) (i : Fin p) : Word ι :=
  (layer S s i).map fun q => (q.1, ((address S q.2).2 : ℂ))

def restore (S : Slice n p) (i : Fin p) (q : ι × ℂ) : ι × ℂ :=
  (q.1, S.u i * q.2)

theorem address_spec (S : Slice n p) {z : ℂ} (hz : z ^ (n * p) = 1) :
    S.u (address S z).1 * ((address S z).2 : ℂ) = z := by
  rw [← S.coe_e]
  simp [address, hz]

theorem row_on (S : Slice n p) (s : Word ι) (i : Fin p) : On n (row S s i) := by
  intro q hq
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hq
  exact (address S x.2).2.property

theorem row_restore (S : Slice n p) {s : Word ι} (hs : On (n * p) s) (i : Fin p) :
    (row S s i).map (restore S i) = layer S s i := by
  rw [row, Multiset.map_map]
  refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
  intro q hq
  have h := Multiset.mem_filter.mp hq
  change (q.1, S.u i * ((address S q.2).2 : ℂ)) = q
  rw [← h.2, address_spec S (hs q h.1)]

theorem layer_sum (S : Slice n p) (s : Word ι) : ∑ i, layer S s i = s := by
  induction s using Multiset.induction with
  | empty => simp [layer]
  | cons a s ih =>
    have h (i : Fin p) : layer S (a ::ₘ s) i =
        (if (address S a.2).1 = i then ({a} : Word ι) else 0) + layer S s i := by
      unfold layer
      rw [Multiset.filter_cons]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ih,
      Multiset.singleton_add]

theorem rows_inj (S : Slice n p) {s t : Word ι} (hs : On (n * p) s)
    (ht : On (n * p) t) (he : row S s = row S t) : s = t := by
  calc
    s = ∑ i, (row S s i).map (restore S i) := by simp only [row_restore S hs, layer_sum]
    _ = ∑ i, (row S t i).map (restore S i) := by rw [he]
    _ = t := by simp only [row_restore S ht, layer_sum]

theorem rows_card (S : Slice n p) (s : Word ι) :
    s.card = ∑ i, (row S s i).card := by
  simp only [row, Multiset.card_map, ← Multiset.card_sum, layer_sum]

theorem values_layer (S : Slice n p) (a : ι → ℂ) {s : Word ι}
    (hs : On (n * p) s) (i : Fin p) :
    values a (layer S s i) = (values a (row S s i)).map (fun x => S.u i * x) := by
  rw [← row_restore S hs i]
  simp only [values, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro q _
  exact mul_left_comm _ _ _

private theorem sum_scale (b : ℂ) (s : Multiset ℂ) :
    (s.map (fun x => b * x)).sum = b * s.sum := by
  simpa only [id_eq, Multiset.map_id', Multiset.map_id] using
    (Multiset.sum_map_mul_left (s := s) (a := b) (f := id))

theorem row_free (S : Slice n p) {a : ι → ℂ} {s : Word ι}
    (hs : On (n * p) s) (hf : Free (values a s)) (i : Fin p) :
    Free (values a (row S s i)) := by
  intro t ht ht0 hsum
  have hle : values a (layer S s i) ≤ values a s :=
    Multiset.map_le_map (Multiset.filter_le _ _)
  rw [values_layer S a hs i] at hle
  apply hf _ ((Multiset.map_le_map ht).trans hle)
  · exact fun h => ht0 (Multiset.map_eq_zero.mp h)
  · rw [sum_scale, hsum, mul_zero]

theorem rows_sum (S : Slice n p) (a : ι → ℂ) {s : Word ι} (hs : On (n * p) s) :
    (values a s).sum = ∑ i, S.u i * (values a (row S s i)).sum := by
  let v : Word ι →+ ℂ :=
    { toFun := fun t => (values a t).sum
      map_zero' := by simp [values]
      map_add' := fun t u => by simp [values] }
  calc
    _ = ∑ i, v (layer S s i) := (congrArg v (layer_sum S s)).symm.trans (map_sum v _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change (values a (layer S s i)).sum = _
      rw [values_layer S a hs i, sum_scale]

theorem values_mem {D : IntermediateField ℚ ℂ} {a : ι → ℂ} (ha : ∀ j, a j ∈ D)
    {s : Word ι} (hs : On n s) : (values a s).sum ∈ K D n := by
  apply (K D n).toSubfield.multiset_sum_mem
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
  exact (K D n).mul_mem (le_K D n (ha _)) (F_le_K D n (mem_F (hs q hq)))

/-- The mass of an arbitrary word family is bounded by the product of the
masses of its individual row images. The lengths within a row may vary. -/
theorem row_mass_le (S : Slice n p) (A : Finset (Word ι))
    (hA : ∀ s ∈ A, On (n * p) s) {r : ℝ} (hr : 0 ≤ r) :
    ∑ s ∈ A, r ^ s.card ≤ ∏ i, ∑ t ∈ A.image (fun s => row S s i), r ^ t.card := by
  let T (i : Fin p) := A.image (fun s => row S s i)
  have hinj : Set.InjOn (row S) A := fun s hs t ht => rows_inj S (hA s hs) (hA t ht)
  have sub : A.image (row S) ⊆ Fintype.piFinset T := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨s, hs, rfl⟩
  rw [Finset.prod_univ_sum (κ := fun _ => Word ι) T (fun _ t => r ^ t.card)]
  calc
    _ = ∑ f ∈ A.image (row S), ∏ i, r ^ (f i).card := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_pow_eq_pow_sum, ← rows_card]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => pow_nonneg hr _

/-- Equality of two targets becomes a vanishing sum of row differences. -/
theorem rows_sub_sum (S : Slice n p) {a : ι → ℂ} {s t : Word ι}
    (hs : On (n * p) s) (ht : On (n * p) t) (he : (values a s).sum = (values a t).sum) :
    ∑ i, S.u i * ((values a (row S s i)).sum - (values a (row S t i)).sum) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← rows_sum S a hs, ← rows_sum S a ht, he, sub_self]

/-- The only possible change in the vector of row sums is a common translation. -/
theorem row_differences {D : IntermediateField ℚ ℂ} {m : ℕ} (hD : Fresh D m)
    (hn : 0 < n) (hp : p.Prime) (hm : n * p ∣ m) (h : ¬ p ∣ n) (S : Slice n p)
    {a : ι → ℂ} (ha : ∀ i, a i ∈ D) {s t : Word ι}
    (hs : On (n * p) s) (ht : On (n * p) t) (he : (values a s).sum = (values a t).sum) :
    ∀ i j, (values a (row S s i)).sum - (values a (row S t i)).sum =
      (values a (row S s j)).sum - (values a (row S t j)).sum := by
  exact (hD hn hp hm h S _ (fun i => (K D n).sub_mem
    (values_mem ha (row_on S s i)) (values_mem ha (row_on S t i)))).mp
      (rows_sub_sum S hs ht he)

/-- A repeated prime allows no translations. Equal targets determine each row sum. -/
theorem row_eq_of_dvd {E : IntermediateField ℚ ℂ} {c M : ℕ}
    (hE : E ⊓ F M ≤ F c) (hn : 0 < n) (hp : p.Prime)
    (hcn : c ∣ n) (hM : n * p ∣ M) (h : p ∣ n) (S : Slice n p)
    {a : ι → ℂ} (ha : ∀ i, a i ∈ E) {s t : Word ι}
    (hs : On (n * p) s) (ht : On (n * p) t) (he : (values a s).sum = (values a t).sum) :
    ∀ i, (values a (row S s i)).sum = (values a (row S t i)).sum := by
  have h0 := (FieldAxes.sum_dvd S hE hn hp hcn hM h _
    (fun i => (K E n).sub_mem (values_mem ha (row_on S s i))
      (values_mem ha (row_on S t i)))).mp (rows_sub_sum S hs ht he)
  exact fun i => sub_eq_zero.mp (h0 i)

/-- One repeated prime can be removed without changing the weight per occurrence. -/
theorem Bound.repeated {E : IntermediateField ℚ ℂ} {c M : ℕ}
    (hE : E ⊓ F M ≤ F c) (hn : 0 < n) (hp : p.Prime)
    (hcn : c ∣ n) (hM : n * p ∣ M) (h : p ∣ n)
    {a : ι → ℂ} (ha : ∀ i, a i ∈ E) {r : ℝ} (hr : 0 ≤ r)
    (hb : Bound n a r) : Bound (n * p) a r := by
  intro β A hA
  by_cases h0 : A.Nonempty
  · obtain ⟨t, ht⟩ := h0
    let S := slice hn hp
    apply (row_mass_le S A (fun s hs => (hA s hs).1) hr).trans
    apply Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hr _)
    intro i _
    apply hb (values a (row S t i)).sum
    intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs0, hs1, hs2⟩ := hA s hs
    obtain ⟨ht0, ht1, _⟩ := hA t ht
    exact ⟨row_on S s i, row_eq_of_dvd hE hn hp hcn hM h S ha hs0 ht0
      (hs1.trans ht1.symm) i, row_free S hs0 hs2 i⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0]
    simp

end Unity.WeightedField
