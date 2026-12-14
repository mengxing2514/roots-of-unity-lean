module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charges on the child with fewer leaves

The weight of a subtree is the sum of its vertex weights, including its root.
At each internal vertex the charge is the logarithm of one plus the weight of
the child with fewer leaves. A tie selects the right child.
-/

namespace Unity.TreeCharge

noncomputable section

/-- A full ordered binary tree with a real weight at every vertex. -/
inductive Tree where
  | leaf (weight : ℝ)
  | fork (weight : ℝ) (left right : Tree)

namespace Tree

def leaves : Tree → ℕ
  | .leaf _ => 1
  | .fork _ l r => l.leaves + r.leaves

def total : Tree → ℝ
  | .leaf w => w
  | .fork w l r => l.total + r.total + w

def Nonneg : Tree → Prop
  | .leaf w => 0 ≤ w
  | .fork w l r => 0 ≤ w ∧ l.Nonneg ∧ r.Nonneg

def smaller (l r : Tree) : Tree := if l.leaves < r.leaves then l else r

def charge : Tree → ℝ
  | .leaf _ => 0
  | .fork _ l r => l.charge + r.charge + Real.log (1 + (smaller l r).total)

theorem one_le_leaves (t : Tree) : (1 : ℝ) ≤ t.leaves := by
  induction t with
  | leaf w => simp [leaves]
  | fork w l r il ir => rw [leaves, Nat.cast_add]; linarith

theorem total_nonneg (t : Tree) (h : t.Nonneg) : 0 ≤ t.total := by
  induction t with
  | leaf w => exact h
  | fork w l r il ir =>
    obtain ⟨hw, hl, hr⟩ := h
    exact add_nonneg (add_nonneg (il hl) (ir hr)) hw

private theorem log_weight {s a : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) :
    Real.log (1 + a) ≤ Real.log s + a / s := by
  have hs' : 0 < s := by linarith
  have ha' : 0 < 1 + a := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hs')
  rw [Real.log_div ha'.ne' hs'.ne', add_div] at h
  have h' : 1 / s ≤ 1 := (div_le_iff₀ hs').2 (by linarith)
  linarith

private theorem log_parent {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    Real.log (s + t) ≤ Real.log t + 1 := by
  have ht : 0 < t := by linarith
  have hp : 0 < s + t := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp ht)
  rw [Real.log_div hp.ne' ht.ne'] at h
  have h' : (s + t) / t ≤ 2 := (div_le_iff₀ ht).2 (by linarith)
  linarith

private theorem join {s t a b w x y : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hx : x + Real.log s + 1 + 2 * a / s ≤ s + 2 * a)
    (hy : y + Real.log t + 1 + 2 * b / t ≤ t + 2 * b) :
    x + y + Real.log (1 + a) + Real.log (s + t) + 1 +
        2 * (a + b + w) / (s + t) ≤ s + t + 2 * (a + b + w) := by
  have hs' : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have hp : 0 < s + t := by linarith
  have h₁ : 2 * a / (s + t) ≤ a / s := by
    apply (div_le_div_iff₀ hp hs').2
    nlinarith [mul_le_mul_of_nonneg_right hst ha]
  have h₂ : 2 * b / (s + t) ≤ 2 * b / t :=
    div_le_div_of_nonneg_left (by linarith) ht (by linarith)
  have h₃ : 2 * w / (s + t) ≤ 2 * w := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ s + t by linarith) hw]
  have h₄ : 2 * (a + b + w) / (s + t) ≤ a / s + 2 * b / t + 2 * w := by
    rw [mul_add, mul_add, add_div, add_div]
    exact add_le_add (add_le_add h₁ h₂) h₃
  have h₅ : 2 * a / s = 2 * (a / s) := mul_div_assoc _ _ _
  linarith only [hx, hy, h₄, h₅, log_weight hs ha, log_parent hs hst]

/-- The potential pays for a larger weight at any vertex, including a leaf. -/
theorem charge_potential (t : Tree) (h : t.Nonneg) :
    t.charge + Real.log t.leaves + 1 + 2 * t.total / t.leaves ≤
      t.leaves + 2 * t.total := by
  induction t with
  | leaf w => simp [leaves, charge, total]
  | fork w l r il ir =>
    obtain ⟨hw, hl, hr⟩ := h
    simp only [charge, leaves, total, Nat.cast_add, smaller]
    split
    · next hlt =>
        have hle : (l.leaves : ℝ) ≤ r.leaves := by exact_mod_cast hlt.le
        exact join l.one_le_leaves hle (l.total_nonneg hl) (r.total_nonneg hr) hw
          (il hl) (ir hr)
    · next hge =>
        have hle : (r.leaves : ℝ) ≤ l.leaves := by exact_mod_cast le_of_not_gt hge
        have hj := join r.one_le_leaves hle (r.total_nonneg hr) (l.total_nonneg hl) hw
          (ir hr) (il hl)
        rw [add_comm r.charge l.charge, add_comm (r.leaves : ℝ) (l.leaves : ℝ),
          add_comm r.total l.total] at hj
        exact hj

/-- The linear bound for charges on smaller children, with explicit constants. -/
theorem charge_le (t : Tree) (h : t.Nonneg) :
    t.charge ≤ t.leaves + 2 * t.total := by
  have hn : 0 ≤ (t.leaves : ℝ) := le_trans zero_le_one t.one_le_leaves
  have hw : 0 ≤ 2 * t.total / t.leaves :=
    div_nonneg (mul_nonneg (by norm_num) (t.total_nonneg h)) hn
  linarith only [t.charge_potential h, Real.log_nonneg t.one_le_leaves, hw]

/-- Absorb the term in F/L from the total point weight bound. The coefficients A, B, C are independent
of the tree in the intended application. Only C needs a sign assumption. -/
theorem absorb (t : Tree) (h : t.Nonneg) {A B C L F : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) (hlarge : 4 * C ≤ L) (hF : 0 ≤ F)
    (h42 : t.total ≤ A * t.leaves + F / L)
    (hloc : F ≤ B * t.leaves + C * t.charge) :
    F ≤ 2 * (B + C * (1 + 2 * A)) * t.leaves := by
  have hhalf : 2 * C * (F / L) ≤ F / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hF]
  have hcharge : t.charge ≤ t.leaves + 2 * (A * t.leaves + F / L) := by
    linarith only [t.charge_le h, h42]
  linarith only [hloc, hhalf, mul_le_mul_of_nonneg_left hcharge hC]

end Tree

/-- The labels at each fork are the simplified weight b and the factors B, Z'. -/
inductive Record where
  | leaf
  | fork (b B Z : ℝ) (left right : Record)

namespace Record

def Valid : Record → Prop
  | .leaf => True
  | .fork b B Z l r =>
      0 < b ∧ b ≤ 1 ∧ 1 ≤ B ∧ 1 ≤ Z ∧ l.Valid ∧ r.Valid

def product : Record → ℝ
  | .leaf => 1
  | .fork b _ _ l r => l.product * r.product * b

def penalty : Record → ℝ
  | .leaf => 0
  | .fork _ B Z l r => l.penalty + r.penalty + (2 * Real.log B + Real.log Z)

/-- The weight at a leaf is one. At a fork we write -log b for log (1/b). -/
def weighted (L : ℝ) : Record → Tree
  | .leaf => .leaf 1
  | .fork b B Z l r =>
      .fork (1 + (-Real.log b + (2 * Real.log B + Real.log Z)) / L)
        (l.weighted L) (r.weighted L)

/-- The two local inputs of the density argument. The bound for B uses b ≤ w.
For Z' one may use log (1+x) ≤ x, or Z' = 1 when that factor is absent. -/
def Local (L C : ℝ) : Record → Prop
  | .leaf => True
  | .fork b B Z l r =>
    let D := (Tree.smaller (l.weighted L) (r.weighted L)).total
    B ≤ 1 + (-Real.log b) / L + C * D ∧ Z ≤ 1 + C * D ∧
      l.Local L C ∧ r.Local L C

theorem product_pos (r : Record) (h : r.Valid) : 0 < r.product := by
  induction r with
  | leaf => exact zero_lt_one
  | fork b B Z l r il ir =>
    obtain ⟨hb, _, _, _, hl, hr⟩ := h
    exact mul_pos (mul_pos (il hl) (ir hr)) hb

theorem penalty_nonneg (r : Record) (h : r.Valid) : 0 ≤ r.penalty := by
  induction r with
  | leaf => exact le_rfl
  | fork b B Z l r il ir =>
    obtain ⟨_, _, hB, hZ, hl, hr⟩ := h
    rw [penalty]
    linarith only [il hl, ir hr, Real.log_nonneg hB, Real.log_nonneg hZ]

theorem weighted_nonneg (r : Record) (h : r.Valid) {L : ℝ} (hL : 0 < L) :
    (r.weighted L).Nonneg := by
  induction r with
  | leaf => exact zero_le_one
  | fork b B Z l r il ir =>
    obtain ⟨hb, hb', hB, hZ, hl, hr⟩ := h
    refine ⟨add_nonneg zero_le_one (div_nonneg ?_ hL.le), il hl, ir hr⟩
    linarith only [Real.log_nonpos hb.le hb', Real.log_nonneg hB, Real.log_nonneg hZ]

theorem total_eq (r : Record) (h : r.Valid) (L : ℝ) :
    (r.weighted L).total = 2 * (r.weighted L).leaves - 1 +
      (-Real.log r.product + r.penalty) / L := by
  induction r with
  | leaf => norm_num [weighted, Tree.total, Tree.leaves, product, penalty]
  | fork b B Z l r il ir =>
    obtain ⟨hb, _, _, _, hl, hr⟩ := h
    have pl := l.product_pos hl
    have pr := r.product_pos hr
    rw [weighted, Tree.total, Tree.leaves, Nat.cast_add, product, penalty, il hl, ir hr,
      Real.log_mul (mul_pos pl pr).ne' hb.ne', Real.log_mul pl.ne' pr.ne']
    ring

theorem loss_le (r : Record) {L : ℝ} (hL : 0 < L)
    (h41 : Real.exp (-4 * (r.weighted L).leaves * L) ≤ r.product) :
    -Real.log r.product / L ≤ 4 * (r.weighted L).leaves := by
  have h := Real.log_le_log (Real.exp_pos _) h41
  rw [Real.log_exp] at h
  apply (div_le_iff₀ hL).2
  linarith only [h]

/-- Bound the total point weight with coefficient six using the product cutoff. -/
theorem budget_le (r : Record) (h : r.Valid) {L : ℝ} (hL : 0 < L)
    (h41 : Real.exp (-4 * (r.weighted L).leaves * L) ≤ r.product) :
    (r.weighted L).total ≤ 6 * (r.weighted L).leaves + r.penalty / L := by
  rw [r.total_eq h L, add_div]
  linarith only [r.loss_le hL h41]

private theorem log_factor {x C a B : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hB : 1 ≤ B) (hb : B ≤ 1 + a + C * x) :
    Real.log B ≤ C + Real.log (1 + x) + a := by
  have hprod : B ≤ (1 + C + a) * (1 + x) := by
    nlinarith only [hx, hC, hb, mul_nonneg ha hx]
  have h₁ : 0 < 1 + C + a := by linarith
  have h₂ : 0 < 1 + x := by linarith
  have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hB) hprod
  rw [Real.log_mul h₁.ne' h₂.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos h₁]

theorem penalty_local (r : Record) (h : r.Valid) {L C : ℝ} (hL : 0 < L)
    (hC : 0 ≤ C) (hlocal : r.Local L C) :
    r.penalty ≤ 3 * C * ((r.weighted L).leaves - (1 : ℝ)) +
      3 * (r.weighted L).charge + 2 * (-Real.log r.product / L) := by
  induction r with
  | leaf => simp [penalty, weighted, Tree.leaves, Tree.charge, product]
  | fork b B Z l r il ir =>
    obtain ⟨hb, hb', hB, hZ, hl, hr⟩ := h
    obtain ⟨hB', hZ', hlocl, hlocr⟩ := hlocal
    have hd : 0 ≤ (Tree.smaller (l.weighted L) (r.weighted L)).total := by
      unfold Tree.smaller
      split
      · exact Tree.total_nonneg _ (l.weighted_nonneg hl hL)
      · exact Tree.total_nonneg _ (r.weighted_nonneg hr hL)
    have ha := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hb.le hb')) hL.le
    have h₁ := log_factor hd hC ha hB hB'
    have h₂ := log_factor hd hC (le_refl (0 : ℝ)) hZ (by simpa only [add_zero] using hZ')
    have pl := l.product_pos hl
    have pr := r.product_pos hr
    rw [penalty, weighted, Tree.leaves, Nat.cast_add, Tree.charge, product,
      Real.log_mul (mul_pos pl pr).ne' hb.ne', Real.log_mul pl.ne' pr.ne']
    rw [neg_add, neg_add, add_div, add_div]
    linarith only [il hl hlocl, ir hr hlocr, h₁, h₂]

/-- Given the product cutoff and the local density estimates, the full loss is linear in k. -/
theorem penalty_le (r : Record) (h : r.Valid) {L C : ℝ} (hL : 12 ≤ L)
    (hC : 0 ≤ C) (hlocal : r.Local L C)
    (h41 : Real.exp (-4 * (r.weighted L).leaves * L) ≤ r.product) :
    r.penalty ≤ (6 * C + 94) * (r.weighted L).leaves := by
  have hp : 0 < L := by linarith
  have hloc : r.penalty ≤ (3 * C + 8) * (r.weighted L).leaves +
      3 * (r.weighted L).charge := by
    linarith only [r.penalty_local h hp hC hlocal, r.loss_le hp h41, hC]
  have result := Tree.absorb _ (r.weighted_nonneg h hp) (by norm_num : (0 : ℝ) ≤ 3)
    hp (by linarith : 4 * 3 ≤ L) (r.penalty_nonneg h) (r.budget_le h hp h41) hloc
  linarith only [result]

end Record

end

end Unity.TreeCharge
