module

public import UnityRelations.MomentInductionLists
public import UnityRelations.MomentInductionStep

@[expose] public section

/-!
# Uniform moment estimates by induction on the number of axes

The threshold is chosen before t. A single upper bound for t works
for every list and every model satisfying the local inequalities.
-/

namespace Unity.MomentInduction
open Unity.MomentInsertion Unity.MergedAxes Unity.RectangleEntropy
noncomputable section

variable {M : Moments} {V : List ℕ → ℝ} {θ t D A : ℝ} {qStar : ℕ}
  {Q B : List ℕ} {p q : ℕ}

def cutoff (θ : ℝ) (qStar : ℕ) : ℕ := max (max 1 qStar) ⌈128/θ⌉₊

def timeBound (θ D A : ℝ) (qStar : ℕ) : ℝ :=
  Real.log (1 + Real.exp (-A)) / (4 * Real.exp (D * cutoff θ qStar))

theorem timeBound_pos (θ D A : ℝ) (qStar : ℕ) : 0 < timeBound θ D A qStar :=
  div_pos (Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))) (by positivity)

theorem half_lt_fraction (hθ : 0 < θ) : 1/2 < fraction θ := by
  unfold fraction
  linarith

theorem fraction_lt_one (hθ : θ ≤ 1) : fraction θ < 1 := by
  unfold fraction
  linarith

theorem cutoff_spec (hθ : 0 < θ) (h : cutoff θ qStar < q) :
    2 ≤ q ∧ qStar ≤ q ∧ 128 ≤ θ * (q : ℝ) := by
  unfold cutoff at h
  have hn : (⌈128/θ⌉₊ : ℝ) ≤ q := by exact_mod_cast (show ⌈128/θ⌉₊ ≤ q by omega)
  have hq := (div_le_iff₀ hθ).mp ((Nat.le_ceil (128/θ)).trans hn)
  exact ⟨by omega,by omega,by rwa [mul_comm]⟩

/-- The ratio estimate is used separately to construct the entropy input. -/
def ListBounds (θ D A : ℝ) : Prop :=
  ∀ Q, Allowed (fraction θ) Q → ∀ p : ℕ, peak Q ≤ p →
    Real.log (Q.prod : ℝ) ≤ D*p ∧ eta A Q ≤ 1

def Conclusion (M : Moments) (θ A : ℝ) : Prop :=
  ∀ Q p, Allowed (fraction θ) (p :: Q) → peak Q ≤ p →
    M.E Q p ≤ target A Q p ∧ eta A Q ≤ 1 ∧ M.E Q p ≤ fast A p

theorem small_estimate (hθ : 0 < θ) (ht : 0 < t) (ht' : t ≤ timeBound θ D A qStar)
    (hb : ListBounds θ D A) (hl : LocalEstimates M V θ t qStar)
    (hQ : Allowed (fraction θ) Q) (hsmall : peak Q ≤ cutoff θ qStar) (hp : 1 ≤ p) :
    M.E Q p ≤ Real.exp (-A*p) := by
  have hm : (0 : ℝ) < Q.prod := by
    exact_mod_cast prod_pos Q (hQ.axes (half_lt_fraction hθ))
  have hsize := (Real.log_le_iff_le_exp hm).mp (hb Q hQ _ hsmall).1
  have he : 4*t*(Q.prod : ℝ) ≤ Real.log (1 + Real.exp (-A)) := by
    refine (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4*t)).trans ?_
    have hb' := (le_div_iff₀ (by positivity : 0 < 4 * Real.exp (D * cutoff θ qStar))).mp ht'
    linarith only [hb']
  have hu := Real.exp_le_exp.mpr he
  rw [Real.exp_log (by positivity)] at hu
  have hzero : 0 ≤ Real.exp (4*t*(Q.prod : ℝ)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  refine (hl.mass Q hQ p hp).trans ?_
  conv_rhs => rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ hzero (by linarith only [hu]) p

/-- Induction hypotheses available for lists with at most n old axes. -/
def Shorter (M : Moments) (θ A : ℝ) (n : ℕ) : Prop :=
  ∀ P : List ℕ, P.length ≤ n → ∀ d, Allowed (fraction θ) (d :: P) → peak P ≤ d →
    M.E P d ≤ target A P d ∧ M.E P d ≤ fast A d

theorem point_of_shorter (hθ : 0 < θ) (hA : 1000 ≤ A) (ht : 0 < t)
    (ht' : t ≤ timeBound θ D A qStar) (hb : ListBounds θ D A)
    (hl : LocalEstimates M V θ t qStar) (hB : Allowed (fraction θ) B)
    (ih : Shorter M θ A B.length) : V B ≤ Real.exp (-(9/10)*A) := by
  by_cases h : B = []
  · subst B
    have hsmall : peak [] ≤ cutoff θ qStar := le_trans (le_max_left 1 qStar) (le_max_left _ _)
    refine hl.empty.trans ((small_estimate hθ ht ht' hb hl hB hsmall le_rfl).trans ?_)
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  have hpeak : 1 < peak B := by
    obtain ⟨b,T,rfl⟩ := List.exists_cons_of_ne_nil h
    exact le_trans (hB.axes (half_lt_fraction hθ) b (List.mem_cons_self ..)) (le_max_left b _)
  obtain ⟨C,e,hC⟩ := peak_split hpeak
  have hperm := allowed_perm hB e
  have hlen := e.length_eq
  rw [List.length_cons] at hlen
  rw [hl.reorder e]
  exact (hl.holder C _ hperm hC).trans (point_bound hA hpeak.le (M.nonneg _ _)
    (ih C (by omega) _ hperm hC).2)

theorem large_estimate (hθ : 0 < θ) (hθ' : θ ≤ 1) (hD : 1 ≤ D)
    (hA : 1000*(D+1) ≤ A) (ht : 0 < t) (ht' : t ≤ timeBound θ D A qStar)
    (hb : ListBounds θ D A) (hl : LocalEstimates M V θ t qStar)
    (hQ : Allowed (fraction θ) (p :: q :: B)) (hmax : peak B ≤ q) (hp : q ≤ p)
    (hlarge : cutoff θ qStar < q) (ih : Shorter M θ A B.length) :
    M.E (q :: B) p ≤ target A (q :: B) p := by
  obtain ⟨hq,hstar,hθq⟩ := cutoff_spec hθ hlarge
  obtain ⟨hrlo,hrhalf,hrhi⟩ := order_bounds hθ hθ' hθq
  have ha := half_lt_fraction hθ
  have hqB := allowed_tail hQ
  have hB := allowed_tail hqB
  have haxes := hB.axes ha
  have hdelete : Allowed (fraction θ) (p :: B) := allowed_tail (allowed_perm hQ (.swap ..))
  have hmerge : Allowed (fraction θ) (momentOrder q θ :: B) :=
    allowed_step hQ (.merge p q _ B hp hmax (by omega) hrlo)
  have hprefix : PrefixBounds M B (momentOrder q θ) A := by
    intro P d T e _
    obtain ⟨had,hd,hP⟩ := ordered_prefix ha hmerge e
    exact (ih P hP d had hd).2
  have hsize := (hb B hB _ hmax).1
  have hins := thirteen hprefix haxes hsize hD hA (by omega) hrhalf
  have heta := (hb (q :: B) hqB q (max_le le_rfl hmax)).2
  have hpoint := point_of_shorter hθ (by linarith only [hD,hA]) ht ht' hb hl hB ih
  obtain ⟨H,S,Z,hsplit⟩ := hl.split B q p hQ hmax hp hstar
  exact induction_step hsplit hD hA hq hp hθ hθ' hθq (prod_pos B haxes)
    (hb B hB p (hmax.trans hp)).1 heta (ih B le_rfl p hdelete (hmax.trans hp)).1 hins
    (fun s hs => hl.mono B hB _ s (by omega) hs) hpoint

/-- The moment bound, uniform in the list and in the choice of a
positive parameter below timeBound. -/
theorem of_local_estimates (hθ : 0 < θ) (hθ' : θ ≤ 1) (hD : 1 ≤ D)
    (hA : 1000*(D+1) ≤ A) (ht : 0 < t) (ht' : t ≤ timeBound θ D A qStar)
    (hb : ListBounds θ D A) (hl : LocalEstimates M V θ t qStar) :
    Conclusion M θ A := by
  have hall : ∀ n : ℕ, Shorter M θ A n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q hlen p hQ hp
      have hQ' := allowed_tail hQ
      obtain ⟨hsize,heta⟩ := hb Q hQ' p hp
      have hm := prod_pos Q (hQ'.axes (half_lt_fraction hθ))
      suffices hu : M.E Q p ≤ target A Q p from
        ⟨hu,hu.trans (budget_fast hm heta hD hA hsize)⟩
      rcases le_or_gt (peak Q) (cutoff θ qStar) with hs | hg
      · exact (small_estimate hθ ht ht' hb hl hQ' hs ((peak_pos Q).trans hp)).trans
          (budget_lower hm (eta_nonneg A Q))
      have hq : 1 < peak Q := lt_of_le_of_lt
        (le_trans (le_max_left 1 qStar) (le_max_left _ _)) hg
      obtain ⟨B,e,hmax⟩ := peak_split hq
      have hlen' := e.length_eq
      rw [List.length_cons] at hlen'
      rw [moment_perm M e,target_perm e]
      exact large_estimate hθ hθ' hD hA ht ht' hb hl (allowed_perm hQ (e.cons p))
        hmax hp hg (ih B.length (by omega))
  intro Q p hQ hp
  obtain ⟨hu,hfast⟩ := hall Q.length Q le_rfl p hQ hp
  exact ⟨hu,(hb Q (allowed_tail hQ) p hp).2,hfast⟩

end
end Unity.MomentInduction
