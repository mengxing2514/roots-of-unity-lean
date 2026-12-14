module

public import UnityRelations.GrowthCount
public import UnityRelations.GrowthDirections

/-!
## Substitution in independent directions

The directions are fixed, and a word over the ground field is substituted
in each direction.  Independence rules out cancellation between lines.
It also lets us recover every word, including all its multiplicities.
-/

@[expose] public section
noncomputable section
namespace Unity.Growth

open Unity.RootColour Unity.Words Unity.CyclotomicSlice
open scoped Classical

private theorem sub_sum {ι : Type*} (I : Finset ι) (f : ι → Multiset ℂ)
    (s : Multiset ℂ) (hs : s ≤ ∑ i ∈ I, f i) :
    ∃ t : ι → Multiset ℂ, (∀ i ∈ I, t i ≤ f i) ∧ ∑ i ∈ I, t i = s := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.sum_empty, Multiset.le_zero] at hs
    exact ⟨fun _ => 0, by simp, by simp [hs]⟩
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at hs
    let u := s - ∑ j ∈ I, f j
    have hu : u ≤ f i := Multiset.sub_le_iff_le_add.mpr hs
    have ht : s - u ≤ ∑ j ∈ I, f j :=
      Multiset.sub_le_iff_le_add.mpr Multiset.le_add_sub
    obtain ⟨t, htt, he⟩ := ih _ ht
    refine ⟨Function.update t i u, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa using hu
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
        exact htt j h
    · rw [Finset.sum_insert hi, Function.update_self]
      have e : (∑ j ∈ I, Function.update t i u j) = ∑ j ∈ I, t j :=
        Finset.sum_congr rfl fun j hj =>
          Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      rw [e, he, add_comm, Multiset.sub_add_cancel (Multiset.sub_le_self ..)]

private theorem scale_sum (a : ℂ) (s : Multiset ℂ) :
    (s.map (fun z => a*z)).sum = a*s.sum := by
  simpa using (Multiset.sum_map_mul_left (a := a) (s := s) (f := id))

private theorem unscale {a : ℂ} (ha : a ≠ 0) {s t : Multiset ℂ}
    (ht : t ≤ s.map (fun z => a*z)) :
    ∃ r ≤ s, r.map (fun z => a*z) = t := by
  refine ⟨t.map (fun z => a⁻¹*z), ?_, ?_⟩
  · have := Multiset.map_le_map (f := fun z => a⁻¹*z) ht
    simpa only [Multiset.map_map, Function.comp_def, inv_mul_cancel_left₀ ha,
      Multiset.map_id'] using this
  · simp only [Multiset.map_map, Function.comp_def, mul_inv_cancel_left₀ ha,
      Multiset.map_id']

theorem root_mul {x y : ℂ} (hx : IsRoot x) (hy : IsRoot y) : IsRoot (x*y) := by
  obtain ⟨m, hm, he⟩ := hx
  obtain ⟨n, hn, hf⟩ := hy
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, he, one_pow, one_mul, Nat.mul_comm, pow_mul, hf, one_pow]

/-- A unit word whose entries all lie in a specified subfield. -/
structure Admissible (K : Subfield ℂ) (s : Multiset ℂ) : Prop where
  roots : ∀ z ∈ s, IsRoot z
  ground : ∀ z ∈ s, z ∈ K
  total : s.sum = 1
  free : Free s

variable {ι : Type*} [Fintype ι] {K : Subfield ℂ} {a : ι → ℂ}
  {s t : ι → Multiset ℂ}

def splice (a : ι → ℂ) (s : ι → Multiset ℂ) : Multiset ℂ :=
  ∑ i, (s i).map (fun z => a i*z)

theorem card_splice (a : ι → ℂ) (s : ι → Multiset ℂ) :
    (splice a s).card = ∑ i, (s i).card := by
  simp only [splice, Multiset.card_sum, Multiset.card_map]

theorem sum_splice (a : ι → ℂ) (s : ι → Multiset ℂ) :
    (splice a s).sum = ∑ i, a i * (s i).sum := by
  simp only [splice, Multiset.sum_sum, scale_sum]

private theorem vanish_separately (ha : LinearIndependent K a)
    {u : ι → Multiset ℂ} (hg : ∀ i, ∀ z ∈ u i, z ∈ K) (he : (splice a u).sum = 0) :
    ∀ i, (u i).sum = 0 := by
  let c : ι → K := fun i => ⟨(u i).sum, K.multiset_sum_mem _ (hg i)⟩
  have h : ∑ i, c i • a i = 0 := by
    rw [sum_splice] at he
    convert he using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (u i).sum * a i = a i * (u i).sum
    rw [mul_comm]
  intro i
  exact congrArg (fun x : K => (x : ℂ)) (Fintype.linearIndependent_iff.mp ha c h i)

theorem free_splice (ha : LinearIndependent K a) (hs : ∀ i, Admissible K (s i)) :
    Free (splice a s) := by
  intro u hu hne hz
  obtain ⟨v, hv, hsum⟩ := sub_sum Finset.univ (fun i => (s i).map (fun z => a i*z)) u hu
  choose r hr he using fun i => unscale (ha.ne_zero i) (hv i (Finset.mem_univ i))
  have hru : splice a r = u := by
    unfold splice
    simp_rw [he]
    exact hsum
  have hzero := vanish_separately ha (u := r)
    (fun i z h => (hs i).ground _ (Multiset.mem_of_le (hr i) h)) (hru ▸ hz)
  have hempty : ∀ i, r i = 0 := by
    intro i
    by_contra h
    exact (hs i).free _ (hr i) h (hzero i)
  apply hne
  rw [← hru]
  simp [splice, hempty]

theorem splice_mem (ha : LinearIndependent K a) (har : ∀ i, IsRoot (a i))
    (hsum : ∑ i, a i = 1) (hs : ∀ i, Admissible K (s i)) :
    splice a s ∈ words (∑ i, (s i).card) := by
  refine mem_words.mpr ⟨card_splice .., ?_, ?_, free_splice ha hs⟩
  · intro z hz
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hi
    exact root_mul (har i) ((hs i).roots y hy)
  · rw [sum_splice]
    simp_rw [fun i => (hs i).total, mul_one]
    exact hsum

private theorem separate (ha : LinearIndependent K a) {i j : ι} (hij : i ≠ j)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ 0) (he : a i*x = a j*y) : False := by
  classical
  let f : ι → K := fun k => if k = i then ⟨x,hx⟩ else 0
  let g : ι → K := fun k => if k = j then ⟨y,hy⟩ else 0
  have h : (∑ k, f k • a k) = ∑ k, g k • a k := by
    simp only [f, g, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change x * a i = y * a j
    rw [mul_comm x, mul_comm y, he]
  have hi := Fintype.linearIndependent_iffₛ.mp ha _ _ h i
  have heq : (⟨x,hx⟩ : K) = 0 := by simpa [f, g, hij] using hi
  exact hn (congrArg (fun z : K => (z : ℂ)) heq)

theorem coeff_splice (w : Bool) (ha : LinearIndependent K a)
    (hs : ∀ i, Admissible K (s i)) :
    coeff w (splice a s) = ∏ i, coeff w (s i) := by
  unfold splice
  rw [coeff_sum]
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact coeff_map w (fun _ _ h => mul_left_cancel₀ (ha.ne_zero i) h) _
  · intro i _ j _ hij z hz hz'
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hz'
    exact separate ha hij ((hs i).ground _ hx) ((hs j).ground _ hy)
      ((hs i).roots _ hx).ne_zero he.symm

private theorem count_on_line (ha : LinearIndependent K a) (hs : ∀ i, Admissible K (s i))
    (i : ι) {x : ℂ} (hx : x ∈ K) (hn : x ≠ 0) :
    (splice a s).count (a i*x) = (s i).count x := by
  rw [splice, Multiset.count_sum', Finset.sum_eq_single i]
  · exact Multiset.count_map_eq_count' _ _ (fun _ _ h => mul_left_cancel₀ (ha.ne_zero i) h) _
  · intro j _ hji
    apply Multiset.count_eq_zero.mpr
    intro hz
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hz
    exact separate ha hji.symm hx ((hs j).ground _ hy) hn he.symm
  · simp

theorem splice_inj (ha : LinearIndependent K a) (hs : ∀ i, Admissible K (s i))
    (ht : ∀ i, Admissible K (t i)) (e : splice a s = splice a t) : s = t := by
  funext i
  apply Multiset.ext.mpr
  intro x
  by_cases h : x ∈ s i ∨ x ∈ t i
  · have hm : x ∈ K ∧ x ≠ 0 := by
      rcases h with h | h
      · exact ⟨(hs i).ground x h, ((hs i).roots x h).ne_zero⟩
      · exact ⟨(ht i).ground x h, ((ht i).roots x h).ne_zero⟩
    rw [← count_on_line ha hs i hm.1 hm.2, ← count_on_line ha ht i hm.1 hm.2, e]
  · simp only [not_or] at h
    rw [Multiset.count_eq_zero.mpr h.1, Multiset.count_eq_zero.mpr h.2]

end Unity.Growth
