import UniformCount.Score

/-!
Sequential prediction in a fixed node. The state records the previously
revealed values of each colour, with multiplicities. A tie predicts false.
-/

namespace UniformCount.BitScore

noncomputable section

variable (F : BitScore) {ι : Type}

def predict (x : ℂ) (s : Bool → Multiset ℂ) : Bool :=
  decide (F.delta x (s true) < F.delta x (s false))

private def push (s : Bool → Multiset ℂ) (x : ℂ) (c b : Bool) : Multiset ℂ :=
  if c = b then x ::ₘ s b else s b

private def encodeFrom (v : ι → ℂ) (color : ι → Bool) :
    (Bool → Multiset ℂ) → List ι → List Bool
  | _, [] => []
  | s, i :: l => (F.predict (v i) s != color i) ::
      encodeFrom v color (push s (v i) (color i)) l

def errorMask (v : ι → ℂ) (color : ι → Bool) (l : List ι) : List Bool :=
  F.encodeFrom v color (fun _ => 0) l

def mistakes (v : ι → ℂ) (color : ι → Bool) (l : List ι) : ℕ :=
  (F.errorMask v color l).count true

private def decodeFrom (v : ι → ℂ) :
    (Bool → Multiset ℂ) → List ι → List Bool → List Bool
  | s, i :: l, e :: es =>
      let c := F.predict (v i) s != e
      c :: decodeFrom v (push s (v i) c) l es
  | _, _, _ => []

def decodeMask (v : ι → ℂ) (l : List ι) (mask : List Bool) : List Bool :=
  F.decodeFrom v (fun _ => 0) l mask

private theorem decode_encode (v : ι → ℂ) (color : ι → Bool) (l : List ι)
    (s : Bool → Multiset ℂ) :
    F.decodeFrom v s l (F.encodeFrom v color s l) = l.map color := by
  have cancel (b c : Bool) : (b != (b != c)) = c := by
    cases b <;> cases c <;> rfl
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp only [encodeFrom, decodeFrom, cancel, ih, List.map_cons]

@[simp] theorem decodeMask_errorMask (v : ι → ℂ) (color : ι → Bool) (l : List ι) :
    F.decodeMask v l (F.errorMask v color l) = l.map color :=
  F.decode_encode v color l _

theorem errorMask_injective_on_list (v : ι → ℂ) (l : List ι) {c d : ι → Bool}
    (h : F.errorMask v c l = F.errorMask v d l) : ∀ i ∈ l, c i = d i := by
  apply List.map_inj_left.mp
  rw [← F.decodeMask_errorMask v c, h, F.decodeMask_errorMask]

theorem errorMask_injective (v : ι → ℂ) (l : List ι) (all : ∀ i, i ∈ l) :
    Function.Injective (fun color => F.errorMask v color l) := by
  intro c d h
  exact funext (fun i => F.errorMask_injective_on_list v l h i (all i))

@[simp] theorem errorMask_length (v : ι → ℂ) (color : ι → Bool) (l : List ι) :
    (F.errorMask v color l).length = l.length := by
  suffices ∀ s, (F.encodeFrom v color s l).length = l.length from this _
  induction l with
  | nil => intro s; rfl
  | cons i l ih => intro s; simp only [encodeFrom, List.length_cons, ih]

theorem mistakes_le_length (v : ι → ℂ) (color : ι → Bool) (l : List ι) :
    F.mistakes v color l ≤ l.length :=
  List.count_le_length.trans_eq (F.errorMask_length v color l)

/-- The inequality for one prediction, before enlarging the opposite side. -/
theorem predict_bound (x : ℂ) (s : Bool → Multiset ℂ) (c : Bool) :
    (if F.predict x s != c then (1 : ℝ) else 0) ≤
      F.delta x (s c) + (1 - F.delta x (s (!c))) := by
  have ht := F.delta_nonneg x (s true)
  have hf := F.delta_nonneg x (s false)
  have ut := F.delta_le_one x (s true)
  have uf := F.delta_le_one x (s false)
  cases c <;> by_cases h : F.delta x (s true) < F.delta x (s false) <;>
    simp [predict, h] <;> linarith

private def side (v : ι → ℂ) (color : ι → Bool) (l : List ι) (b : Bool) : Multiset ℂ :=
  Multiset.ofList ((l.filter (fun i => color i != !b)).map v)

private theorem side_le (v : ι → ℂ) (color : ι → Bool) (l : List ι) (b : Bool) :
    side v color l b ≤ Multiset.ofList (l.map v) :=
  Multiset.coe_le.mpr ((List.filter_sublist.map v).subperm)

private theorem push_side (v : ι → ℂ) (color : ι → Bool) (l : List ι) (i : ι)
    (s : Bool → Multiset ℂ) (b : Bool) :
    push s (v i) (color i) b + side v color l b = s b + side v color (i :: l) b := by
  have cons (x : ℂ) (xs : List ℂ) :
      Multiset.ofList (x :: xs) = x ::ₘ Multiset.ofList xs := rfl
  have test : (color i != !b) = true ↔ color i = b := by
    cases color i <;> cases b <;> decide
  unfold side push
  rw [List.filter_cons]
  by_cases h : color i = b
  · rw [ite_eq_left (test.mpr h), ite_eq_left h, List.map_cons, cons, Multiset.cons_add,
      Multiset.add_cons]
  · rw [ite_eq_right (mt test.mp h), ite_eq_right h]

private theorem push_delta (x : ℂ) (s : Bool → Multiset ℂ) (c : Bool) :
    F.H (push s x c false) + F.H (push s x c true) =
      F.H (s false) + F.H (s true) + F.delta x (s c) := by
  cases c <;> simp [push, delta]
  ring

private theorem decision_from (v : ι → ℂ) (color : ι → Bool) (bg : ι → Multiset ℂ)
    (l : List ι) (s : Bool → Multiset ℂ)
    (cover : ∀ i ∈ l, s (!color i) + side v color l (!color i) ≤ bg i) :
    ((F.encodeFrom v color s l).count true : ℝ) + (F.H (s false) + F.H (s true)) ≤
      F.H (s false + side v color l false) + F.H (s true + side v color l true) +
        (l.map (fun i => 1 - F.delta (v i) (bg i))).sum := by
  induction l generalizing s with
  | nil => simp [encodeFrom, side]
  | cons i l ih =>
    have next := ih (push s (v i) (color i)) (by
      intro j hj
      rw [push_side]
      exact cover j (List.mem_cons_of_mem i hj))
    rw [push_side, push_side, F.push_delta] at next
    have sub : s (!color i) ≤ bg i :=
      le_trans (Multiset.le_add_right _ _) (cover i (by simp))
    have loss := F.delta_anti (v i) sub
    have step := F.predict_bound (v i) s (color i)
    rw [encodeFrom, List.count_cons, Nat.cast_add, List.map_cons, List.sum_cons]
    cases h : F.predict (v i) s != color i <;> simp [h] at step ⊢ <;> linarith

/-- A deterministic bound with an arbitrary larger background for each block.
The background may include future values of the opposite colour. -/
theorem decision_bound (v : ι → ℂ) (color : ι → Bool) (bg : ι → Multiset ℂ)
    (l : List ι)
    (cover : ∀ i ∈ l,
      Multiset.ofList ((l.filter (fun j => color j != color i)).map v) ≤ bg i) :
    (F.mistakes v color l : ℝ) ≤ 2 * F.H (Multiset.ofList (l.map v)) +
      (l.map (fun i => 1 - F.delta (v i) (bg i))).sum := by
  have h := F.decision_from v color bg l (fun _ => 0) (by
    intro i hi
    simpa only [zero_add, side, Bool.not_not] using cover i hi)
  simp only [F.empty, zero_add, add_zero] at h
  rw [two_mul]
  exact h.trans (add_le_add (add_le_add (F.mono (side_le v color l false))
    (F.mono (side_le v color l true))) le_rfl)

end
end UniformCount.BitScore
