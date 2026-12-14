module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
The entropy argument for rectangles of differences.
All entropy assumptions are stated on finite sets of variable names.
The ordinary monotonicity and submodularity rules suffice for the copy argument.
-/

namespace Unity.RectangleEntropy

variable {ι : Type*} [DecidableEq ι]

/-- Joint entropy on finite families, with the three polymatroid rules. -/
structure Entropy (ι : Type*) [DecidableEq ι] where
  val : Finset ι → ℝ
  empty : val ∅ = 0
  mono : ∀ {X Y}, X ⊆ Y → val X ≤ val Y
  submod : ∀ X Y, val (X ∪ Y) + val (X ∩ Y) ≤ val X + val Y

instance : CoeFun (Entropy ι) (fun _ => Finset ι → ℝ) := ⟨Entropy.val⟩

namespace Entropy

variable (H : Entropy ι) (X Y Z : Finset ι)

/-- Conditional entropy of X given Z. -/
def cond : ℝ := H (X ∪ Z) - H Z

/-- Conditional mutual information. -/
def information : ℝ := H (X ∪ Z) + H (Y ∪ Z) - H (X ∪ (Y ∪ Z)) - H Z

/-- The variables in X determine the variables in Y. -/
def Knows : Prop := H (X ∪ Y) = H X

theorem subadd : H (X ∪ Y) ≤ H X + H Y := by
  have h0 : 0 ≤ H (X ∩ Y) := H.empty ▸ H.mono (Finset.empty_subset _)
  exact (le_add_of_nonneg_right h0).trans (H.submod X Y)

theorem common : H ((X ∪ Y) ∪ Z) + H Z ≤ H (X ∪ Z) + H (Y ∪ Z) := by
  have hu : (X ∪ Y) ∪ Z ⊆ (X ∪ Z) ∪ (Y ∪ Z) := by
    intro i hi
    simp only [Finset.mem_union] at *
    tauto
  have hi : Z ⊆ (X ∪ Z) ∩ (Y ∪ Z) := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hi, Finset.mem_union_right _ hi⟩
  exact (add_le_add (H.mono hu) (H.mono hi)).trans (H.submod _ _)

theorem condition_le : H.cond X (Y ∪ Z) ≤ H.cond X Z := by
  unfold cond
  rw [← Finset.union_assoc]
  linarith only [H.common X Y Z]

theorem cond_le : H.cond X Z ≤ H X := by
  unfold cond
  linarith only [H.subadd X Z]

variable {H X Y Z}

theorem knows_of_subset (H : Entropy ι) (h : Y ⊆ X) : H.Knows X Y := by
  unfold Knows
  rw [Finset.union_eq_left.mpr h]

theorem Knows.entropy_le (h : H.Knows X Y) : H Y ≤ H X := by
  exact (H.mono (Finset.subset_union_right (s₁ := X) (s₂ := Y))).trans_eq h

theorem Knows.weaken (h : H.Knows X Y) (sub : X ⊆ Z) : H.Knows Z Y := by
  apply le_antisymm _ (H.mono Finset.subset_union_left)
  have hu : Z ∪ Y ⊆ Z ∪ (X ∪ Y) :=
    Finset.union_subset_union (by exact fun _ h' => h') Finset.subset_union_right
  have hi : X ⊆ Z ∩ (X ∪ Y) := fun i h' =>
    Finset.mem_inter.mpr ⟨sub h', Finset.mem_union_left _ h'⟩
  have hm : H (Z ∪ Y) + H X ≤ H Z + H (X ∪ Y) :=
    (add_le_add (H.mono hu) (H.mono hi)).trans (H.submod _ _)
  rw [show H (X ∪ Y) = H X from h] at hm
  exact le_of_add_le_add_right hm

theorem Knows.pair (h : H.Knows X Y) (k : H.Knows X Z) : H.Knows X (Y ∪ Z) := by
  unfold Knows
  rw [← Finset.union_assoc]
  exact (k.weaken (Finset.subset_union_left (s₂ := Y))).trans h

theorem Knows.transitive (h : H.Knows X Y) (k : H.Knows Y Z) : H.Knows X Z := by
  have hh : H (X ∪ Y) = H X := h
  have hk : H ((X ∪ Y) ∪ Z) = H (X ∪ Y) := k.weaken Finset.subset_union_right
  apply le_antisymm _ (H.mono Finset.subset_union_left)
  exact (H.mono (Finset.union_subset_union Finset.subset_union_left
    (show Z ⊆ Z from fun _ hz => hz))).trans_eq (hk.trans hh)

/-- A common function may be counted only once. -/
theorem fork (h : H.Knows X Z) (k : H.Knows Y Z) :
    H (X ∪ Y) + H Z ≤ H X + H Y := by
  have hs := H.common X Y Z
  rw [show H (X ∪ Z) = H X from h, show H (Y ∪ Z) = H Y from k] at hs
  exact (add_le_add_left (H.mono Finset.subset_union_left) _).trans hs

end Entropy

/-- The first draw is A itself, the second is A' conditional on (B,C).
D and D' are the fourth corners, U and U' the respective differences.
W is both A − A' and U − U'. -/
structure Variables (ι : Type*) where
  a : Finset ι
  a' : Finset ι
  b : Finset ι
  c : Finset ι
  d : Finset ι
  d' : Finset ι
  u : Finset ι
  u' : Finset ι
  w : Finset ι

variable (H : Entropy ι) (v : Variables ι) (h : ℝ)

/-- Consequences of the rectangle identity and the conditional sampling law.
The equalities for the copy are the three marginal equalities used below. -/
structure Law : Prop where
  ha : H v.a = h
  hb : H v.b = h
  hc : H v.c = h
  hd : H v.d = h
  fourth : H.Knows (v.a ∪ (v.b ∪ v.c)) v.d
  u_of_cd : H.Knows (v.d ∪ v.c) v.u
  u'_of_cd' : H.Knows (v.d' ∪ v.c) v.u'
  b_of_au : H.Knows (v.a ∪ v.u) v.b
  w_of_aa' : H.Knows (v.a ∪ v.a') v.w
  w_of_uu' : H.Knows (v.u ∪ v.u') v.w
  copy_ac : H (v.a' ∪ v.c) = H (v.a ∪ v.c)
  copy_abc : H (v.a' ∪ (v.b ∪ v.c)) = H (v.a ∪ (v.b ∪ v.c))
  copy_dc : H (v.d' ∪ v.c) = H (v.d ∪ v.c)
  independent : H ((v.a ∪ v.a') ∪ (v.b ∪ v.c)) + H (v.b ∪ v.c) =
    H (v.a ∪ (v.b ∪ v.c)) + H (v.a' ∪ (v.b ∪ v.c))

def deficit : ℝ := 3 * h - H ((v.a ∪ (v.b ∪ v.c)) ∪ v.d)

variable {H v h}

theorem deficit_eq (e : Law H v h) :
    deficit H v h = 3 * h - H (v.a ∪ (v.b ∪ v.c)) := by
  unfold deficit
  exact congrArg (fun x : ℝ => 3 * h - x) e.fourth

theorem deficit_nonneg (e : Law H v h) : 0 ≤ deficit H v h := by
  rw [deficit_eq e]
  linarith only [e.ha, e.hb, e.hc, H.subadd v.b v.c, H.subadd v.a (v.b ∪ v.c)]

theorem input_lower (e : Law H v h) :
    h - deficit H v h ≤ H.cond v.a (v.b ∪ v.c) := by
  rw [deficit_eq e]
  unfold Entropy.cond
  linarith only [e.hb, e.hc, H.subadd v.b v.c]

/-- Independence given B,C, together with subadditivity given C. -/
theorem information_copies (e : Law H v h) :
    H.information (v.a ∪ v.a') v.b v.c ≤ 2 * H.information v.a v.b v.c := by
  unfold Entropy.information
  linarith only [e.independent, e.copy_ac, e.copy_abc, H.common v.a v.a' v.c]

/-- Given both draws the remaining information in (U,U') includes B. -/
theorem difference_cost (e : Law H v h) :
    H.cond v.w v.c ≤ H.cond (v.u ∪ v.u') v.c -
      H.cond v.b ((v.a ∪ v.a') ∪ v.c) := by
  let X := (v.u ∪ v.u') ∪ v.c
  let Y := (v.a ∪ v.a') ∪ v.c
  have hx : H.Knows X (v.w ∪ v.c) :=
    (e.w_of_uu'.weaken Finset.subset_union_left).pair
      (H.knows_of_subset Finset.subset_union_right)
  have hy : H.Knows Y (v.w ∪ v.c) :=
    (e.w_of_aa'.weaken Finset.subset_union_left).pair
      (H.knows_of_subset Finset.subset_union_right)
  have hu : v.a ∪ v.u ⊆ X ∪ Y := by
    intro i hi
    simp only [X, Y, Finset.mem_union] at *
    tauto
  have hb : H (v.b ∪ Y) ≤ H (X ∪ Y) :=
    ((e.b_of_au.weaken hu).pair (H.knows_of_subset Finset.subset_union_right)).entropy_le
  change H (v.w ∪ v.c) - H v.c ≤ H X - H v.c - (H (v.b ∪ Y) - H Y)
  linarith only [hb, Entropy.fork hx hy]

theorem middle_bound (e : Law H v h) :
    H.cond v.w v.c ≤ 2 * H.cond v.d v.c - H.cond v.b v.c +
      2 * H.information v.a v.b v.c := by
  have hu : H (v.u ∪ v.c) ≤ H (v.d ∪ v.c) :=
    (e.u_of_cd.pair (H.knows_of_subset Finset.subset_union_right)).entropy_le
  have hv : H (v.u' ∪ v.c) ≤ H (v.d' ∪ v.c) :=
    (e.u'_of_cd'.pair (H.knows_of_subset Finset.subset_union_right)).entropy_le
  have h₁ := difference_cost e
  have h₂ := information_copies e
  unfold Entropy.cond at h₁ ⊢
  unfold Entropy.information at h₂ ⊢
  rw [show v.b ∪ ((v.a ∪ v.a') ∪ v.c) = (v.a ∪ v.a') ∪ (v.b ∪ v.c) by ac_rfl] at h₁
  linarith only [h₁, h₂, hu, hv, e.copy_dc, H.common v.u v.u' v.c]

/-- Keeping H(B | C) inside the mutual information saves one deficit. -/
theorem middle_le_two (e : Law H v h) :
    2 * H.cond v.d v.c - H.cond v.b v.c + 2 * H.information v.a v.b v.c ≤
      h + 2 * deficit H v h := by
  rw [deficit_eq e]
  unfold Entropy.cond Entropy.information
  linarith only [e.ha, e.hb, e.hc, e.hd, H.subadd v.a v.c, H.subadd v.b v.c,
    H.subadd v.d v.c]

theorem seven_stronger (e : Law H v h) :
    H.cond v.w (v.b ∪ v.c) ≤ h + 2 * deficit H v h :=
  (H.condition_le _ _ _).trans ((middle_bound e).trans (middle_le_two e))

/-- Three conditional entropy inequalities with the weaker final coefficient. -/
theorem seven (e : Law H v h) :
    H.cond v.w (v.b ∪ v.c) ≤ H.cond v.w v.c ∧
    H.cond v.w v.c ≤ 2 * H.cond v.d v.c - H.cond v.b v.c +
      2 * H.information v.a v.b v.c ∧
    2 * H.cond v.d v.c - H.cond v.b v.c + 2 * H.information v.a v.b v.c ≤
      h + 3 * deficit H v h := by
  exact ⟨H.condition_le _ _ _, middle_bound e, by
    linarith only [middle_le_two e, deficit_nonneg e]⟩

/-- The conditional mean of the entropy gain hypothesis.
The conditional pair is sampled independently with the specified marginal. -/
def Gain (H : Entropy ι) (v : Variables ι) (γ cost : ℝ) : Prop :=
  γ * (H.cond v.a (v.b ∪ v.c) - cost) ≤
    H.cond v.w (v.b ∪ v.c) - H.cond v.a (v.b ∪ v.c)

theorem eight_stronger (e : Law H v h) {γ cost : ℝ} (hγ : 0 ≤ γ)
    (gain : Gain H v γ cost) :
    γ / (3 + γ) * (h - cost) ≤ deficit H v h := by
  unfold Gain at gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 3 + γ)]
  nlinarith only [gain, seven_stronger e, input_lower e,
    mul_le_mul_of_nonneg_left (input_lower e) hγ]

theorem eight (e : Law H v h) {γ cost : ℝ} (hγ : 0 ≤ γ)
    (gain : Gain H v γ cost) :
    γ / (4 + γ) * (h - cost) ≤ deficit H v h := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 4 + γ)]
  have h' := eight_stronger e hγ gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 3 + γ)] at h'
  nlinarith only [h', deficit_nonneg e]

/-- Average the entropy gain over the conditional distributions. The three sum formulas
are the definitions of the conditional entropies and the mean cost. -/
theorem gain_of_fibres {α : Type*} (S : Finset α) (p input output cost : α → ℝ)
    {γ k : ℝ} (hp : ∀ i ∈ S, 0 ≤ p i)
    (hi : H.cond v.a (v.b ∪ v.c) = ∑ i ∈ S, p i * input i)
    (ho : H.cond v.w (v.b ∪ v.c) = ∑ i ∈ S, p i * output i)
    (hk : k = ∑ i ∈ S, p i * cost i)
    (inc : ∀ i ∈ S, γ * (input i - cost i) ≤ output i - input i) :
    Gain H v γ k := by
  unfold Gain
  rw [hi, ho, hk, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hS
  linarith only [mul_le_mul_of_nonneg_left (inc i hS) (hp i hS)]

/-! ### Recovering the complete square from the disjoint rectangles and bridges -/

variable {z : ℕ → ℕ → Finset ι} {N : ℕ} {δ : ℝ}

/-- The first n rows and columns. Only coordinates within the grid are used. -/
def square (z : ℕ → ℕ → Finset ι) (n : ℕ) : Finset ι :=
  (Finset.range n).biUnion fun i => (Finset.range n).biUnion fun j => z i j

/-- Four entries on successive rows and columns beginning at n. -/
def block (z : ℕ → ℕ → Finset ι) (n : ℕ) : Finset ι :=
  (z n n ∪ z n (n+1)) ∪ (z (n+1) n ∪ z (n+1) (n+1))

/-- Cell entropy, the rectangle entropy, and the functional consequence of
z i j = z i b − z a b + z a j on the given grid. -/
structure Grid (H : Entropy ι) (z : ℕ → ℕ → Finset ι) (N : ℕ) (h δ : ℝ) : Prop where
  cell : ∀ i j, i < N → j < N → H (z i j) ≤ h
  rectangle : ∀ n, n + 1 < N → H (block z n) ≤ 3 * h - δ
  fill : ∀ i j a b, i < N → j < N → a < N → b < N →
    H.Knows (z i b ∪ z a b ∪ z a j) (z i j)

private theorem knows_union {X : Finset ι} (s : Finset ℕ) (f : ℕ → Finset ι)
    (hk : ∀ i ∈ s, H.Knows X (f i)) : H.Knows X (s.biUnion f) := by
  induction s using Finset.induction_on with
  | empty => simp [Entropy.Knows]
  | @insert i s _ ih =>
    rw [Finset.biUnion_insert]
    exact (hk i (Finset.mem_insert_self _ _)).pair (ih fun j hj =>
      hk j (Finset.mem_insert_of_mem hj))

private theorem knows_square {X : Finset ι} {n : ℕ}
    (hk : ∀ i j, i < n → j < n → H.Knows X (z i j)) :
    H.Knows X (square z n) := by
  apply knows_union
  intro i hi
  apply knows_union
  intro j hj
  exact hk i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

private theorem cell_subset {i j n : ℕ} (hi : i < n) (hj : j < n) :
    z i j ⊆ square z n := by
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ha⟩⟩

private theorem block_subset {i j n : ℕ} (hi : n ≤ i) (hi' : i < n+2)
    (hj : n ≤ j) (hj' : j < n+2) : z i j ⊆ block z n := by
  have h₁ : i = n ∨ i = n+1 := by omega
  have h₂ : j = n ∨ j = n+1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    intro a ha <;> simp [block, ha]

/-- A single bridge joins the old square and the new two by two block.
The proof explicitly recovers both off-diagonal parts of the enlarged grid. -/
theorem bridge (e : Grid H z N h δ) {n : ℕ} (hn : 1 ≤ n) (hn' : n + 2 ≤ N) :
    H.Knows ((square z n ∪ block z n) ∪ z 0 n) (square z (n+2)) := by
  let X := (square z n ∪ block z n) ∪ z 0 n
  have old {i j} (hi : i < n) (hj : j < n) : H.Knows X (z i j) :=
    H.knows_of_subset ((cell_subset hi hj).trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  have fresh {i j} (hi : n ≤ i) (hi' : i < n+2)
      (hj : n ≤ j) (hj' : j < n+2) : H.Knows X (z i j) :=
    H.knows_of_subset ((block_subset hi hi' hj hj').trans
      (Finset.subset_union_right.trans Finset.subset_union_left))
  have join : H.Knows X (z 0 n) := H.knows_of_subset Finset.subset_union_right
  have complete {i j a b} (hi : i < N) (hj : j < N) (ha : a < N) (hb : b < N)
      (h₁ : H.Knows X (z i b)) (h₂ : H.Knows X (z a b))
      (h₃ : H.Knows X (z a j)) : H.Knows X (z i j) :=
    ((h₁.pair h₂).pair h₃).transitive (e.fill i j a b hi hj ha hb)
  apply knows_square
  intro i j hi hj
  by_cases h₁ : i < n
  · by_cases h₂ : j < n
    · exact old h₁ h₂
    have h₃ : H.Knows X (z 0 j) :=
      complete (by omega) (by omega) (by omega) (by omega) join
        (fresh le_rfl (by omega) le_rfl (by omega))
        (fresh le_rfl (by omega) (by omega) hj)
    exact complete (by omega) (by omega) (by omega) (by omega)
      (old h₁ hn) (old hn hn) h₃
  by_cases h₂ : j < n
  · exact complete (by omega) (by omega) (by omega) (by omega)
      (fresh (by omega) hi le_rfl (by omega)) join (old hn h₂)
  exact fresh (by omega) hi (by omega) hj

/-- The connected collection of differences saves one deficit for each
of the floor (n / 2) vertex-disjoint rectangles. -/
theorem square_entropy (e : Grid H z N h δ) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ N) :
    H (square z n) ≤ (2 * (n : ℝ) - 1) * h - ((n / 2 : ℕ) : ℝ) * δ := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one =>
    have hk : H.Knows (z 0 0) (square z 1) := by
      apply knows_square
      intro i j hi hj
      have hi' : i = 0 := by omega
      have hj' : j = 0 := by omega
      subst i j
      exact H.knows_of_subset (fun _ hm => hm)
    have h1 := hk.entropy_le.trans (e.cell 0 0 hn' hn')
    norm_num
    exact h1
  | more n ih _ =>
    by_cases hz : n = 0
    · subst n
      have hk : H.Knows (block z 0) (square z 2) := by
        apply knows_square
        intro i j hi hj
        exact H.knows_of_subset (block_subset (Nat.zero_le _) hi (Nat.zero_le _) hj)
      have h2 := hk.entropy_le.trans (e.rectangle 0 (by omega))
      norm_num
      exact h2
    have h₁ := (bridge e (n := n) (by omega) hn').entropy_le
    have h₂ := H.subadd (square z n ∪ block z n) (z 0 n)
    have h₃ := H.subadd (square z n) (block z n)
    rw [Nat.add_div_right n (by decide : 0 < 2)]
    push_cast
    linarith only [h₁, h₂, h₃, ih (by omega) (by omega),
      e.cell 0 n (by omega) (by omega), e.rectangle n (by omega)]

/-! ### Integer moment order and the loss in the entropy of a grid -/

/-- The integer moment selected from the entropy gain parameter. -/
noncomputable def momentOrder (q : ℕ) (θ : ℝ) : ℕ :=
  ⌊(1 + θ / 32) * (q : ℝ) / 2⌋₊

theorem pair_count (q : ℕ) :
    (q : ℝ) - 1 ≤ 2 * ((q / 2 : ℕ) : ℝ) ∧
    2 * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
  constructor
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show q ≤ 2 * (q / 2) + 1 by omega)
  · exact_mod_cast (show 2 * (q / 2) ≤ q by omega)

theorem order_upper (q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (momentOrder q θ : ℝ) ≤ (1 + θ/32) * (q : ℝ)/2 :=
  Nat.floor_le (by positivity)

/-- In particular the rounded order still exceeds q / 2 by a fixed
proportion once q is large enough. -/
theorem order_lower (q : ℕ) {θ : ℝ} (hq : 128 ≤ θ * (q : ℝ)) :
    (1 + θ/64) * (q : ℝ)/2 < (momentOrder q θ : ℝ) := by
  unfold momentOrder
  linarith only [hq, Nat.lt_floor_add_one ((1 + θ/32) * (q : ℝ)/2)]

/-- Rounding and the bridge count actually give the coefficient θ / 5.
Here L denotes the nonnegative logarithm of the partition sum. -/
theorem moment_estimate {q : ℕ} {θ s L : ℝ} (e : Grid H z q h δ)
    (hq : 1 ≤ q) (hh : 0 ≤ h) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (loss : θ * (h - (q : ℝ) * s/100) ≤ δ)
    (ref : h ≤ (momentOrder q θ : ℝ) * s + L) :
    H (square z q) - (q : ℝ)^2 * s ≤
      2 * (q : ℝ) * L - θ / 5 * (q : ℝ)^2 * s := by
  have q0 : 0 ≤ (q : ℝ) := by positivity
  have p0 : 0 ≤ ((q / 2 : ℕ) : ℝ) := by positivity
  obtain ⟨low, high⟩ := pair_count q
  have first : H (square z q) ≤
      (2 - θ/2) * (q : ℝ) * h + θ/200 * (q : ℝ)^2 * s := by
    linarith only [square_entropy e q hq le_rfl,
      mul_le_mul_of_nonneg_left loss p0,
      mul_le_mul_of_nonneg_right low (mul_nonneg hθ hh),
      mul_le_mul_of_nonneg_right high (mul_nonneg hθ (mul_nonneg q0 hs)),
      mul_le_mul_of_nonneg_right hθ' hh, hh]
  have upper : h ≤ (1 + θ/32) * (q : ℝ)/2 * s + L := by
    linarith only [ref, mul_le_mul_of_nonneg_right (order_upper q hθ) hs]
  have nonneg : 0 ≤ (2 - θ/2) * (q : ℝ) :=
    mul_nonneg (by linarith only [hθ']) q0
  linarith only [first, mul_le_mul_of_nonneg_left upper nonneg,
    show 0 ≤ θ * (q : ℝ) * L by positivity,
    show 0 ≤ θ * (q : ℝ)^2 * s by positivity,
    show 0 ≤ θ^2 * (q : ℝ)^2 * s by positivity]

/-- The rectangle argument with the weaker pair of constants. -/
theorem nine {q : ℕ} {γ s L : ℝ} (e : Law H v h)
    (grid : Grid H z q h (deficit H v h)) (hq : 1 ≤ q)
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (gain : Gain H v γ ((q : ℝ) * s/100))
    (ref : h ≤ (momentOrder q (γ/(4+γ)) : ℝ) * s + L) :
    H (square z q) - (q : ℝ)^2 * s ≤
      2 * (q : ℝ) * L - (γ/(4+γ)) / 10 * (q : ℝ)^2 * s := by
  have hh : 0 ≤ h := by
    rw [← e.ha, ← H.empty]
    exact H.mono (Finset.empty_subset _)
  have hθ : 0 ≤ γ/(4+γ) := by positivity
  have hθ' : γ/(4+γ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb := moment_estimate grid hq hh hs hL hθ hθ' (eight e hγ gain) ref
  linarith only [hb, show 0 ≤ γ/(4+γ) * (q : ℝ)^2 * s by positivity]

/-- A version with θ = γ / (3 + γ) and coefficient θ / 5.
The reference bound uses the correspondingly larger integer moment. -/
theorem nine_stronger {q : ℕ} {γ s L : ℝ} (e : Law H v h)
    (grid : Grid H z q h (deficit H v h)) (hq : 1 ≤ q)
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (gain : Gain H v γ ((q : ℝ) * s/100))
    (ref : h ≤ (momentOrder q (γ/(3+γ)) : ℝ) * s + L) :
    H (square z q) - (q : ℝ)^2 * s ≤
      2 * (q : ℝ) * L - (γ/(3+γ)) / 5 * (q : ℝ)^2 * s := by
  have hh : 0 ≤ h := by
    rw [← e.ha, ← H.empty]
    exact H.mono (Finset.empty_subset _)
  have hθ : 0 ≤ γ/(3+γ) := by positivity
  have hθ' : γ/(3+γ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact moment_estimate grid hq hh hs hL hθ hθ' (eight_stronger e hγ gain) ref

end Unity.RectangleEntropy
