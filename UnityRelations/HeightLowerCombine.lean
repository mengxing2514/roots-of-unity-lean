module

public import UnityRelations.HeightLowerDirections
public import UnityRelations.HeightLowerOrdered
public import UnityRelations.GrowthLimits

@[expose] public section

/-! Substitution with bounded integer coefficients. Distinct choices
can be recovered from the resulting set of roots alone, before any
coefficients are chosen. -/
noncomputable section
namespace Unity.HeightLower

open Unity.CyclotomicSlice Unity.RootColour Unity.Growth Unity.Variable
open Finset
open scoped Classical

variable {K : Subfield ℂ} {H n : ℕ} {ι : Type} [Fintype ι] {v : ι → ℂ}
  {T U : ι → Finset ℂ}

structure Pool (K : Subfield ℂ) (H : ℕ) (S : Finset ℂ) : Prop where
  roots : ∀ x ∈ S, IsRoot x
  ground : ∀ x ∈ S, x ∈ K
  witness : Witness H S

abbrev Place (T : ι → Finset ℂ) := Σ i, ↥(T i)

def entry (v : ι → ℂ) (T : ι → Finset ℂ) (u : Place T) : ℂ := v u.1 * u.2.val

def combine (v : ι → ℂ) (T : ι → Finset ℂ) : Finset ℂ :=
  univ.image (entry v T)

theorem mem_combine {z : ℂ} : z ∈ combine v T ↔ ∃ i, ∃ x ∈ T i, v i * x = z := by
  constructor
  · intro hz
    obtain ⟨⟨i,x⟩, _, rfl⟩ := mem_image.mp hz
    exact ⟨i, x, x.property, rfl⟩
  · rintro ⟨i,x,hx,rfl⟩
    exact mem_image.mpr ⟨⟨i,⟨x,hx⟩⟩, mem_univ _, rfl⟩

/-- The lines are disjoint away from zero. -/
theorem same_line (hv : LinearIndependent K v) {i j : ι} {x y : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) (hx0 : x ≠ 0) (he : v i * x = v j * y) : i = j := by
  by_contra hij
  let c (k : ι) := (if k = i then x else 0) - (if k = j then y else 0)
  have hc (k) : c k ∈ K := by
    apply K.sub_mem
    · split <;> simp [hx]
    · split <;> simp [hy]
  have hz : ∑ k, v k * c k = 0 := by
    simp only [c, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true, he, sub_self]
  exact hx0 (by simpa [c, hij] using separate hv c hc hz i)

theorem entry_inj (hv : LinearIndependent K v) (hp : ∀ i, Pool K H (T i)) :
    Function.Injective (entry v T) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hi := same_line hv ((hp i).ground x x.property) ((hp j).ground y y.property)
    ((hp i).roots _ x.property).ne_zero (i := i) (j := j) h
  subst j
  have hxy : x = y := Subtype.ext (mul_left_cancel₀ (hv.ne_zero i) h)
  rw [hxy]

theorem recover (hv : LinearIndependent K v) (ht : ∀ i, Pool K H (T i))
    (hu : ∀ i, Pool K H (U i)) (he : combine v T = combine v U) : T = U := by
  have forward {A B : ι → Finset ℂ} (ha : ∀ i, Pool K H (A i))
      (hb : ∀ i, Pool K H (B i)) (h : combine v A = combine v B) (i) : A i ⊆ B i := by
    intro x hx
    have hm : v i * x ∈ combine v B := h ▸ mem_combine.mpr ⟨i, x, hx, rfl⟩
    obtain ⟨j, y, hy, eq⟩ := mem_combine.mp hm
    have hij := same_line hv ((ha i).ground _ hx) ((hb j).ground _ hy)
      ((ha i).roots _ hx).ne_zero eq.symm
    subst j
    exact (mul_left_cancel₀ (hv.ne_zero i) eq) ▸ hy
  exact funext fun i => Subset.antisymm (forward ht hu he i) (forward hu ht he.symm i)

theorem combine_sum (hv : LinearIndependent K v) (ht : ∀ i, Pool K H (T i)) (g : ℂ → ℂ) :
    ∑ z ∈ combine v T, g z = ∑ i, ∑ x ∈ T i, g (v i * x) := by
  rw [combine, sum_image (entry_inj hv ht).injOn, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => sum_coe_sort (T i) (fun x => g (v i * x))

theorem combine_card (hv : LinearIndependent K v) (ht : ∀ i, Pool K H (T i)) :
    (combine v T).card = ∑ i, (T i).card := by
  rw [combine, card_image_of_injective _ (entry_inj hv ht), card_univ, Fintype.card_sigma]
  exact sum_congr rfl fun i _ => Fintype.card_coe (T i)

/-- Since 1 is represented by every direction with coefficient one, it
cannot lie on a single line as soon as there are two directions. -/
theorem combine_avoid [Nontrivial ι] (hv : LinearIndependent K v) (hs : ∑ i, v i = 1)
    (ht : ∀ i, Pool K H (T i)) : 1 ∉ combine v T := by
  intro h
  obtain ⟨i, x, hx, hix⟩ := mem_combine.mp h
  let c (j : ι) := 1 - (if j = i then x else 0)
  have hc (j) : c j ∈ K := by
    apply K.sub_mem K.one_mem
    split
    · exact (ht i).ground _ hx
    · exact K.zero_mem
  have hz : ∑ j, v j * c j = 0 := by
    simp only [c, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true, hs, hix, sub_self]
  obtain ⟨j, hj⟩ := exists_ne i
  simpa [c, hj] using separate hv c hc hz j

theorem combine_witness (hv : LinearIndependent K v) (hs : ∑ i, v i = 1)
    (ht : ∀ i, Pool K H (T i)) : Witness H (combine v T) := by
  choose b hb hsum hfree using fun i => (ht i).witness
  let c : ℂ → ℤ := Function.extend (entry v T) (fun u => b u.1 u.2.val) 0
  have hc (i : ι) (z : ℂ) (hz : z ∈ T i) : c (v i * z) = b i z :=
    (entry_inj hv ht).extend_apply (fun u => b u.1 u.2.val) 0 ⟨i, ⟨z, hz⟩⟩
  have coeff (i) (z) (hz : z ∈ T i) :
      (c (v i * z) : ℂ) * (v i * z) = v i * ((b i z : ℂ) * z) := by
    rw [hc i z hz, mul_left_comm]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, x, hx, rfl⟩ := mem_combine.mp hz
    rw [hc i x hx]
    exact hb i x hx
  · rw [combine_sum hv ht, ← hs]
    refine sum_congr rfl ?_
    intro i _
    calc
      _ = ∑ z ∈ T i, v i * ((b i z : ℂ) * z) := sum_congr rfl (coeff i)
      _ = _ := by rw [← mul_sum, hsum i, mul_one]
  · intro A hA hne hz
    let W (i) := (T i).filter (fun z => v i * z ∈ A)
    let w (i) := ∑ z ∈ W i, (b i z : ℂ) * z
    have hw (i) : w i ∈ K := K.sum_mem fun z h =>
      K.mul_mem (K.intCast_mem _) ((ht i).ground _ (mem_filter.mp h).1)
    have hz' : ∑ i, v i * w i = 0 := by
      have he : (combine v T).filter (· ∈ A) = A := by
        ext x
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
      calc
        _ = ∑ z ∈ combine v T, if z ∈ A then (c z : ℂ) * z else 0 := by
          rw [combine_sum hv ht]
          refine sum_congr rfl ?_
          intro i _
          rw [show w i = ∑ z ∈ W i, (b i z : ℂ) * z from rfl, mul_sum, ← sum_filter]
          exact sum_congr rfl fun z h => (coeff i z (mem_filter.mp h).1).symm
        _ = 0 := by rw [← sum_filter, he, hz]
    obtain ⟨z, hza⟩ := hne
    obtain ⟨i, x, hx, rfl⟩ := mem_combine.mp (hA hza)
    exact hfree i (W i) (filter_subset _ _) ⟨x, mem_filter.mpr ⟨hx, hza⟩⟩
      (separate hv w hw hz' i)

theorem combine_ready [Nontrivial ι] (hv : LinearIndependent K v) (hr : ∀ i, IsRoot (v i))
    (hs : ∑ i, v i = 1) (ht : ∀ i, Pool K H (T i)) :
    Ready H (∑ i, (T i).card) (combine v T) := by
  refine ⟨combine_card hv ht, ?_, combine_avoid hv hs ht, combine_witness hv hs ht⟩
  intro z hz
  obtain ⟨i, x, hx, rfl⟩ := mem_combine.mp hz
  exact root_mul (hr i) ((ht i).roots _ hx)

/-- Independent substitutions followed by all orderings, with the
last root prescribed. -/
theorem pack [DecidableEq ι] [Nontrivial ι] (hh : 1 ≤ H)
    (hv : LinearIndependent K v) (hr : ∀ i, IsRoot (v i)) (hs : ∑ i, v i = 1)
    (P : ι → Finset (Finset ℂ)) (len : ι → ℕ)
    (hg : ∀ i, ∀ S ∈ P i, Pool K H S ∧ S.card = len i) (hn : ∑ i, len i = n) :
    ∃ A : Finset (Fin (n+1) → ℂ), (∀ z ∈ A, z ∈ Distinct H (n+1)) ∧
      A.card = n.factorial * ∏ i, (P i).card := by
  let C := Fintype.piFinset P
  let L := C.image (combine v)
  have valid {T} (h : T ∈ C) (i) := hg i (T i) (Fintype.mem_piFinset.mp h i)
  have inj : Set.InjOn (combine v) C := by
    intro s hs t ht
    exact recover hv (fun i => (valid hs i).1) (fun i => (valid ht i).1)
  have hcard : L.card = ∏ i, (P i).card := by
    rw [show L = C.image (combine v) from rfl, card_image_of_injOn inj]
    exact Fintype.card_piFinset _
  rw [← hcard]
  apply order_all hh L
  intro S hS
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
  have he : ∑ i, (T i).card = n := (sum_congr rfl (fun i _ => (valid hT i).2)).trans hn
  rw [← he]
  exact combine_ready hv hr hs (fun i => (valid hT i).1)

end Unity.HeightLower
end
