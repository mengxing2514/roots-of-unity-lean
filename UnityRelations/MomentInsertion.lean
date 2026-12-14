module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Insertion of a moment below existing axes, from the zero-mass recursion.
Every axis is a list entry. Equal lengths retain their full multiplicity.
-/

namespace Unity.MomentInsertion

/-- F is the mass of zero. E is the sum of the indicated powers away from zero. -/
structure Moments where
  F : List ℕ → ℝ
  E : List ℕ → ℕ → ℝ
  positive : ∀ B, 0 < F B
  nonneg : ∀ B d, 0 ≤ E B d
  reorder : ∀ {B C}, B.Perm C → F B = F C
  append : ∀ B d, F (B ++ [d]) = (F B)^d * (1 + E B d)

/-- Sort the entries strictly less than the new axis. -/
def smallAxes (B : List ℕ) (r : ℕ) : List ℕ :=
  (B.filter fun d => decide (d < r)).insertionSort (· ≤ ·)

/-- All old copies of r belong to this second part. -/
def largeAxes (B : List ℕ) (r : ℕ) : List ℕ :=
  (B.filter fun d => !(decide (d < r))).insertionSort (· ≤ ·)

theorem split_perm (B : List ℕ) (r : ℕ) :
    (smallAxes B r ++ largeAxes B r).Perm B := by
  unfold smallAxes largeAxes
  exact ((List.perm_insertionSort _ _).append
    (List.perm_insertionSort _ _)).trans (List.filter_append_perm _ _)

theorem small_lt {B : List ℕ} {r d : ℕ} (hd : d ∈ smallAxes B r) : d < r := by
  unfold smallAxes at hd
  rw [(List.perm_insertionSort _ _).mem_iff] at hd
  simpa using (List.mem_filter.mp hd).2

theorem large_ge {B : List ℕ} {r d : ℕ} (hd : d ∈ largeAxes B r) : r ≤ d := by
  unfold largeAxes at hd
  rw [(List.perm_insertionSort _ _).mem_iff] at hd
  simpa using (List.mem_filter.mp hd).2

theorem sorted_split (B : List ℕ) (r : ℕ) :
    (smallAxes B r ++ largeAxes B r).Pairwise (· ≤ ·) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_insertionSort _ _, List.pairwise_insertionSort _ _, ?_⟩
  exact fun _ hi _ hj => (small_lt hi).le.trans (large_ge hj)

theorem sorted_insertion (B : List ℕ) (r : ℕ) :
    (smallAxes B r ++ r :: largeAxes B r).Pairwise (· ≤ ·) := by
  apply List.pairwise_append.mpr
  obtain ⟨left, right, sep⟩ := List.pairwise_append.mp (sorted_split B r)
  refine ⟨left, List.pairwise_cons.mpr ⟨fun _ hd => large_ge hd, right⟩, ?_⟩
  intro i hi j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact (small_lt hi).le
  · exact sep i hi j hj

theorem insertion_perm (B : List ℕ) (r : ℕ) :
    (smallAxes B r ++ r :: largeAxes B r).Perm (B ++ [r]) := by
  have hp := (List.perm_middle (l₁ := smallAxes B r) (l₂ := largeAxes B r)
    (a := r)).trans ((split_perm B r).cons r)
  exact hp.trans (List.perm_append_comm (l₁ := [r]) (l₂ := B))

/-- This split is exactly the sorted order of the merged list. -/
theorem insertion_eq_sort (B : List ℕ) (r : ℕ) :
    smallAxes B r ++ r :: largeAxes B r = (B ++ [r]).insertionSort (· ≤ ·) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (sorted_insertion B r) (List.pairwise_insertionSort _ _)
    ((insertion_perm B r).trans (List.perm_insertionSort _ _).symm)

variable (M : Moments)

/-- The logarithmic form of the identity for appending one axis. -/
theorem log_append (B : List ℕ) (d : ℕ) :
    Real.log (M.F (B ++ [d])) = (d : ℝ) * Real.log (M.F B) +
      Real.log (1 + M.E B d) := by
  have h : 0 < 1 + M.E B d := by linarith only [M.nonneg B d]
  rw [M.append, Real.log_mul (pow_pos (M.positive B) d).ne' h.ne', Real.log_pow]

/-- Sum over successive prefix moments, each multiplied by the product of
all later axis lengths. -/
noncomputable def tailSum (P : List ℕ) : List ℕ → ℝ
  | [] => 0
  | d :: T => Real.log (1 + M.E P d) * (T.prod : ℝ) + tailSum (P ++ [d]) T

theorem log_expand (P T : List ℕ) :
    Real.log (M.F (P ++ T)) = (T.prod : ℝ) * Real.log (M.F P) + tailSum M P T := by
  induction T generalizing P with
  | nil => simp [tailSum]
  | cons d T ih =>
    rw [show P ++ d :: T = (P ++ [d]) ++ T by simp, ih, log_append, tailSum,
      List.prod_cons, Nat.cast_mul]
    ring

theorem tail_nonneg (P T : List ℕ) : 0 ≤ tailSum M P T := by
  induction T generalizing P with
  | nil => exact le_rfl
  | cons d T ih =>
    rw [tailSum]
    exact add_nonneg (mul_nonneg (Real.log_nonneg (by linarith only [M.nonneg P d]))
      (Nat.cast_nonneg _)) (ih _)

/-- The old suffix is subtracted with the correct multiplicity, even when
some of the old axes are equal to the inserted one. -/
theorem insertion_identity (B : List ℕ) (r : ℕ) :
    Real.log (1 + M.E B r) =
      tailSum M (smallAxes B r) (r :: largeAxes B r) -
      (r : ℝ) * tailSum M (smallAxes B r) (largeAxes B r) := by
  have h := log_append M B r
  rw [← M.reorder (insertion_perm B r), ← M.reorder (split_perm B r)] at h
  rw [log_expand, log_expand, List.prod_cons, Nat.cast_mul] at h
  linarith only [h]

theorem insertion_log_le (B : List ℕ) (r : ℕ) :
    Real.log (1 + M.E B r) ≤ tailSum M (smallAxes B r) (r :: largeAxes B r) := by
  rw [insertion_identity]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg _ _ _))

/-- The only induction estimates used are for actual ordered prefixes of
the merged list, at axes at least as large as the insertion. -/
def PrefixBounds (B : List ℕ) (r : ℕ) (A : ℝ) : Prop :=
  ∀ (P : List ℕ) (d : ℕ) (T : List ℕ),
    P ++ d :: T = (B ++ [r]).insertionSort (· ≤ ·) → r ≤ d →
    M.E P d ≤ Real.exp (-(99/100) * A * (d : ℝ))

/-- The sum of the successive suffix products. -/
def weightSum : List ℕ → ℕ
  | [] => 0
  | _ :: T => T.prod + weightSum T

theorem weightSum_le (T : List ℕ) (axes : ∀ d ∈ T, 2 ≤ d) : weightSum T ≤ T.prod := by
  induction T with
  | nil => simp [weightSum]
  | cons d T ih =>
    have h := ih fun x hx => axes x (List.mem_cons_of_mem _ hx)
    have hd := Nat.mul_le_mul_right T.prod (axes d (List.mem_cons_self ..))
    rw [weightSum, List.prod_cons]
    omega

theorem prod_pos (T : List ℕ) (axes : ∀ d ∈ T, 2 ≤ d) : 0 < T.prod := by
  induction T with
  | nil => simp
  | cons d T ih =>
    have hd := axes d (List.mem_cons_self ..)
    rw [List.prod_cons]
    exact Nat.mul_pos (by omega) (ih fun x hx => axes x (List.mem_cons_of_mem _ hx))

theorem suffix_weights (B : List ℕ) (r : ℕ) (axes : ∀ d ∈ B, 2 ≤ d) :
    weightSum (r :: largeAxes B r) ≤ 2 * B.prod := by
  have h : ∀ d ∈ smallAxes B r ++ largeAxes B r, 2 ≤ d :=
    fun d hd => axes d ((split_perm B r).mem_iff.mp hd)
  have hs := prod_pos (smallAxes B r) fun d hd => h d (List.mem_append_left _ hd)
  have ht := weightSum_le (largeAxes B r) fun d hd => h d (List.mem_append_right _ hd)
  have hp := Nat.mul_le_mul_right (largeAxes B r).prod (show 1 ≤ (smallAxes B r).prod from hs)
  rw [← List.prod_append, (split_perm B r).prod_eq, one_mul] at hp
  rw [weightSum]
  omega

variable {M} {B : List ℕ} {r : ℕ} {A : ℝ}

theorem ordered_tail_bound (ih : PrefixBounds M B r A) (hA : 0 ≤ A)
    (P T : List ℕ) (eqn : P ++ T = (B ++ [r]).insertionSort (· ≤ ·))
    (large : ∀ d ∈ T, r ≤ d) :
    tailSum M P T ≤ (weightSum T : ℝ) * Real.exp (-(99/100) * A * (r : ℝ)) := by
  induction T generalizing P with
  | nil => simp [weightSum, tailSum]
  | cons d T rec =>
    have hr := large d (List.mem_cons_self ..)
    have hr' : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
    have hex : Real.exp (-(99/100) * A * (d : ℝ)) ≤
        Real.exp (-(99/100) * A * (r : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hr' hA]
    have hlog : Real.log (1 + M.E P d) ≤ Real.exp (-(99/100) * A * (r : ℝ)) := by
      have he := (ih P d T eqn hr).trans hex
      have hp : 0 < 1 + M.E P d := by linarith only [M.nonneg P d]
      linarith only [he, Real.log_le_sub_one_of_pos hp]
    have next := rec (P ++ [d]) (by simpa using eqn)
      (fun x hx => large x (List.mem_cons_of_mem _ hx))
    rw [tailSum, weightSum, Nat.cast_add]
    linarith only [next, mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg T.prod : (0:ℝ) ≤ _)]

/-- Bounding suffix products geometrically removes the factor counting axes. -/
theorem log_bound (ih : PrefixBounds M B r A) (hA : 0 ≤ A) (axes : ∀ d ∈ B, 2 ≤ d) :
    Real.log (1 + M.E B r) ≤ 2 * (B.prod : ℝ) * Real.exp (-(99/100) * A * (r : ℝ)) := by
  have large : ∀ d ∈ r :: largeAxes B r, r ≤ d := List.forall_mem_cons.mpr
    ⟨le_rfl, fun _ h => large_ge h⟩
  have h := ordered_tail_bound ih hA (smallAxes B r) _ (insertion_eq_sort B r) large
  apply (insertion_log_le M B r).trans (h.trans _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast suffix_weights B r axes)
    (Real.exp_pos _).le

private theorem remove_log {x y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : Real.log (1 + x) ≤ y/2) : x ≤ y := by
  by_contra! hxy
  have hp : 0 < 1 + y := by linarith
  have hi : (1 + y)⁻¹ ≤ 1 - y/2 := by
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy')]
  linarith only [Real.one_sub_inv_le_log_of_pos hp, hi,
    Real.log_lt_log hp (show 1 + y < 1 + x by linarith only [hxy]), h]

/-- Insertion estimate. No hypothesis compares r with the largest old axis. -/
theorem thirteen {q : ℕ} {D : ℝ}
    (ih : PrefixBounds M B r A) (axes : ∀ d ∈ B, 2 ≤ d)
    (size : Real.log (B.prod : ℝ) ≤ D * (q : ℝ))
    (hD : 1 ≤ D) (hA : 1000 * (D + 1) ≤ A)
    (hq : 1 ≤ q) (hr : q ≤ 2 * r) :
    M.E B r ≤ Real.exp (-(45/100) * A * (q : ℝ)) := by
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hr' : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hr
  have hA' : 0 ≤ A := by linarith only [hD, hA]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hp : (0 : ℝ) < B.prod := by exact_mod_cast prod_pos B axes
  have hm : (B.prod : ℝ) ≤ Real.exp (D * (q : ℝ)) := by
    simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr size
  have hex : 3 + D * (q : ℝ) + -(99/100) * A * (r : ℝ) ≤
      -(45/100) * A * (q : ℝ) := by
    linarith only [hq', mul_le_mul_of_nonneg_right hA hq0,
      mul_le_mul_of_nonneg_left hr' hA', mul_le_mul_of_nonneg_right hD hq0]
  apply remove_log (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
    linarith only [mul_nonneg hA' hq0]))
  calc
    Real.log (1 + M.E B r) ≤ 2 * (B.prod : ℝ) * Real.exp (-(99/100) * A * (r : ℝ)) :=
      log_bound ih hA' axes
    _ ≤ Real.exp 3 * Real.exp (D * (q : ℝ)) * Real.exp (-(99/100) * A * (r : ℝ)) / 2 := by
      have h4 : 4 ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
      have hm' := mul_le_mul h4 hm hp.le (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_right hm' (Real.exp_pos (-(99/100) * A * (r : ℝ))).le]
    _ ≤ Real.exp (-(45/100) * A * (q : ℝ)) / 2 := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hex) (by norm_num)

/-! ### Threshold sums along arbitrary sequences of merges and deletions -/

/-- Take the maximum with 1 so that the empty list has a positive peak. -/
def peak (B : List ℕ) : ℕ := B.foldr max 1

/-- The two removed axes are the current two largest, with ties allowed.
A permutation can move any desired occurrence to the head before deletion. -/
inductive Move (a : ℝ) : List ℕ → List ℕ → Prop where
  | reorder {X Y} (perm : X.Perm Y) : Move a X Y
  | delete (d : ℕ) (X : List ℕ) : Move a (d :: X) X
  | merge (p q r : ℕ) (X : List ℕ) (hp : q ≤ p) (hq : peak X ≤ q)
      (hu : r ≤ q) (hl : a * (q : ℝ) ≤ (r : ℝ)) :
      Move a (p :: q :: X) (r :: X)

/-- The power exponent β is 1 + δ in the list estimate. -/
noncomputable def weight (β : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ (-β)

/-- Each occurrence of an axis contributes, regardless of its origin. -/
noncomputable def mass (β : ℝ) (x : ℕ) (B : List ℕ) : ℝ :=
  (B.map fun d => if x ≤ d then weight β d else 0).sum

noncomputable def potential (β : ℝ) (x : ℕ) (B : List ℕ) : ℝ :=
  mass β x B - weight β (max x (peak B))

theorem peak_pos (X : List ℕ) : 1 ≤ peak X := by
  induction X with
  | nil => exact le_rfl
  | cons d X ih => exact ih.trans (le_max_right d (peak X))

theorem weight_nonneg (β : ℝ) (d : ℕ) : 0 ≤ weight β d :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

variable {β a : ℝ} {x : ℕ} {X Y : List ℕ}

/-- Choose the exponent once, using only the fixed lower ratio for merging two axes. -/
theorem choose_exponent (ha : 1/2 < a) (ha' : a < 1) :
    ∃ β : ℝ, 1 < β ∧ a ^ (-β) = 2 := by
  have ha₀ : 0 < a := by linarith
  have hl : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha₀ ha')
  refine ⟨Real.log 2 / (-Real.log a), (one_lt_div hl).mpr ?_, ?_⟩
  · have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 2⁻¹)
      (by linarith only [ha] : (2:ℝ)⁻¹ < a)
    rw [Real.log_inv] at hh
    linarith only [hh]
  · rw [Real.rpow_def_of_pos ha₀, mul_neg, ← neg_mul,
      mul_div_cancel₀ _ hl.ne', Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem weight_decreasing (hβ : 0 ≤ β) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    weight β v ≤ weight β u :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr huv) (neg_nonpos.mpr hβ)

theorem merge_weight (ha : 0 < a) (hβ : 0 ≤ β) (hs : a ^ (-β) ≤ 2)
    {q r : ℕ} (hq : 1 ≤ q) (hr : a * (q : ℝ) ≤ (r : ℝ)) :
    weight β r ≤ 2 * weight β q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hh := Real.rpow_le_rpow_of_nonpos (mul_pos ha hq') hr (neg_nonpos.mpr hβ)
  rw [Real.mul_rpow ha.le hq'.le] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hs (weight_nonneg _ _))

private theorem mass_cons (β : ℝ) (x d : ℕ) (X : List ℕ) :
    mass β x (d :: X) = (if x ≤ d then weight β d else 0) + mass β x X := by
  simp [mass]

/-- The increase in threshold mass at any merge is paid for by the
decrease of the current maximum axis. -/
theorem potential_step (ha : 0 < a) (hβ : 0 ≤ β) (hs : a ^ (-β) ≤ 2)
    (hx : 1 ≤ x) (step : Move a X Y) :
    potential β x Y ≤ potential β x X := by
  unfold potential
  cases step with
  | reorder perm =>
    have hm : mass β x _ = mass β x _ :=
      (perm.map (fun d => if x ≤ d then weight β d else 0)).sum_eq
    have hp : peak _ = peak _ := perm.foldr_eq (f := max) 1
    rw [hm, hp]
  | delete d X =>
    rw [mass_cons]
    apply sub_le_sub
    · exact le_add_of_nonneg_left (by split <;> [exact weight_nonneg _ _; exact le_rfl])
    · exact weight_decreasing hβ (hx.trans (le_max_left _ _))
        (max_le_max le_rfl (le_max_right d _))
  | merge p q r X hp hq hu hl =>
    have hold : peak (p :: q :: X) = p := by
      change max p (max q (peak X)) = p
      rw [max_eq_left hq, max_eq_left hp]
    have hnew : peak (r :: X) ≤ q := max_le hu hq
    rw [mass_cons, mass_cons, mass_cons, hold]
    by_cases hxr : x ≤ r
    · have hxq := hxr.trans hu
      rw [ite_eq_left hxr, ite_eq_left (hxq.trans hp), ite_eq_left hxq, max_eq_right (hxq.trans hp)]
      have hw := weight_decreasing hβ (hx.trans (le_max_left x (peak (r :: X))))
        (max_le hxq hnew)
      linarith only [hw, merge_weight ha hβ hs ((peak_pos X).trans hq) hl]
    · rw [ite_eq_right hxr, zero_add]
      apply sub_le_sub
      · have nonneg (d : ℕ) : 0 ≤ if x ≤ d then weight β d else 0 := by
          split <;> [exact weight_nonneg _ _; exact le_rfl]
        exact (le_add_of_nonneg_left (nonneg q)).trans (le_add_of_nonneg_left (nonneg p))
      · exact weight_decreasing hβ (hx.trans (le_max_left _ _))
          (max_le_max le_rfl (hnew.trans hp))

/-- Uniform over the full history of reordering, deletions and repeated merges. -/
theorem threshold_bound (ha : 0 < a) (hβ : 0 ≤ β) (hs : a ^ (-β) ≤ 2)
    (hx : 1 ≤ x) (path : Relation.ReflTransGen (Move a) X Y) :
    mass β x Y ≤ mass β x X + weight β x := by
  have h : potential β x Y ≤ potential β x X := by
    induction path with
    | refl => exact le_rfl
    | tail _ step ih => exact (potential_step ha hβ hs hx step).trans ih
  unfold potential at h
  linarith only [h, weight_nonneg β (max x (peak X)),
    weight_decreasing hβ hx (le_max_left x (peak Y))]

theorem ten (ha : 1/2 < a) (ha' : a < 1) :
    ∃ β : ℝ, 1 < β ∧ ∀ (x : ℕ) (X Y : List ℕ), 1 ≤ x →
      Relation.ReflTransGen (Move a) X Y →
      mass β x Y ≤ mass β x X + weight β x := by
  obtain ⟨β, hβ, hs⟩ := choose_exponent ha ha'
  exact ⟨β, hβ, fun _ _ _ hx path =>
    threshold_bound (by linarith only [ha]) (by linarith only [hβ]) hs.le hx path⟩

end Unity.MomentInsertion
