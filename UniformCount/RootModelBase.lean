import UniformCount.Trial

/-! Inverse positions and exact recovery for a trial with one anchor column. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C : Type}

theorem card_word (J : ℕ) : Fintype.card (Word J) = 2 ^ J := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The slot occupied by column j of source row r. -/
def rowSlot (a : K) (w : World R K S G C) (r : R) (j : K) : R × K :=
  (if j = a then r else (w.1.2.2 j).symm r, j)

@[simp] theorem rowSlot_snd (a : K) (w : World R K S G C) (r : R) (j : K) :
    (rowSlot a w r j).2 = j := rfl

@[simp] theorem src_rowSlot (a : K) (w : World R K S G C) (r : R) (j : K) :
    src a w (rowSlot a w r j) = r := by
  by_cases h : j = a <;> simp [src, rowSlot, h]

@[simp] theorem rowSlot_src (a : K) (w : World R K S G C) (i : R × K) :
    rowSlot a w (src a w i) i.2 = i := by
  rcases i with ⟨r, j⟩
  by_cases h : j = a <;> simp [src, rowSlot, h]

/-- The unused anchor permutation must be recorded to recover the whole base. -/
theorem base_eq_of_shuffle_src [Mul G] (a : K) (z : S → K → G)
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    {w w' : World R K S G C} (hy : shuffled a z w = shuffled a z w')
    (hs : src a w = src a w') (ha : w.1.2.2 a = w'.1.2.2 a) : w.1 = w'.1 := by
  have hr (r : R) : (w.1.1 r, w.1.2.1 r) = (w'.1.1 r, w'.1.2.1 r) := by
    apply hz
    funext j
    have hsrc : src a w' (rowSlot a w r j) = r := by rw [← hs, src_rowSlot]
    have h := congrFun hy (rowSlot a w r j)
    simpa only [shuffled, src_rowSlot, hsrc, rowSlot_snd] using h
  refine Prod.ext (funext fun r => congrArg Prod.fst (hr r))
    (Prod.ext (funext fun r => congrArg Prod.snd (hr r)) ?_)
  funext j
  by_cases hj : j = a
  · exact hj.symm ▸ ha
  · apply Equiv.ext
    intro r
    simpa only [src, ite_eq_right hj] using congrFun hs (r,j)

theorem base_recovery_injective [Mul G] (a : K) (z : S → K → G)
    (hz : Function.Injective (fun p : S × G => fun i => p.2 * z p.1 i))
    (p : R → C) : Function.Injective
      (fun b : Base R K S G => (shuffled a z (b,p), src a (b,p), b.2.2 a)) := by
  intro b b' h
  exact base_eq_of_shuffle_src a z hz (w := (b,p)) (w' := (b',p))
    (congrArg Prod.fst h) (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2) h)

/-- The actual complex contribution of a slot. -/
def slotWeight [Mul G] (a : K) (z : S → K → G) (ρ : G → ℂ) (acoef : K → ℂ)
    (w : World R K S G C) (i : R × K) : ℂ :=
  acoef i.2 * ρ (shuffled a z w i)

variable [Fintype R] [Fintype K]

def rowSlots (a : K) (w : World R K S G C) (r : R) : Finset (R × K) :=
  univ.filter fun i => src a w i = r

@[simp] theorem mem_rowSlots {a : K} {w : World R K S G C} {r : R} {i : R × K} :
    i ∈ rowSlots a w r ↔ src a w i = r := by simp [rowSlots]

theorem rowSlots_eq_image (a : K) (w : World R K S G C) (r : R) :
    rowSlots a w r = univ.image (rowSlot a w r) := by
  ext i
  rw [mem_rowSlots, mem_image]
  constructor
  · intro h
    exact ⟨i.2, mem_univ _, by rw [← h, rowSlot_src]⟩
  · rintro ⟨j, _, rfl⟩
    exact src_rowSlot _ _ _ _

omit [Fintype R] [Fintype K] in
theorem rowSlot_injective (a : K) (w : World R K S G C) (r : R) :
    Function.Injective (rowSlot a w r) := fun _ _ h => congrArg Prod.snd h

@[simp] theorem card_rowSlots (a : K) (w : World R K S G C) (r : R) :
    (rowSlots a w r).card = Fintype.card K := by
  rw [rowSlots_eq_image, card_image_of_injective _ (rowSlot_injective a w r), card_univ]

end UniformCount.Trial
