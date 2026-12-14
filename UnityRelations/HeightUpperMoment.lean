module

public import UnityRelations.HeightUpperGuard

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Rough

open Unity.Correlation Finset
open scoped Classical

open Unity.MomentInsertion Unity.MergedAxes Unity.MomentInduction Unity.EntropyGain
open Unity.PrimeProducts

/-! Moment induction with a lower cutoff. Its initial case concerns
only the empty list, even when the scalar weights have large total mass. -/

structure Regime (g : Guard) (M : Model) (D A : ℝ) : Prop where
  hD : 1 ≤ D
  hA : 1000 * (D + 1) ≤ A
  bounds : ListBounds theta D A
  origin : ∀ p : ℕ, g.z ≤ p → M.moments.E [] p ≤ Real.exp (-A*p)
  peak : M.peakValue [] ≤ Real.exp (-(9/10) * A)
  split : ∀ B q p, g.Holds (p :: q :: B) → MomentInsertion.peak B ≤ q → q ≤ p →
    ∃ H S Z, Split M.moments M.peakValue theta B q p H S Z

namespace Regime
variable {g : Guard} {M : Model} {D A : ℝ} {B Q : List ℕ} {p q : ℕ}

def Short (g : Guard) (M : Model) (A : ℝ) (n : ℕ) : Prop :=
  ∀ P : List ℕ, P.length ≤ n → ∀ d, g.Holds (d :: P) → MomentInsertion.peak P ≤ d →
    M.moments.E P d ≤ target A P d ∧ M.moments.E P d ≤ fast A d

theorem point (h : Regime g M D A) (hB : g.Holds B) (ih : Short g M A B.length) :
    M.peakValue B ≤ Real.exp (-(9/10)*A) := by
  by_cases hb : B = []
  · subst B; exact h.peak
  have hpeak : 1 < MomentInsertion.peak B := by
    obtain ⟨b,T,rfl⟩ := List.exists_cons_of_ne_nil hb
    exact le_trans (hB.allowed.axes (half_lt_fraction theta_pos) b (List.mem_cons_self ..))
      (le_max_left b _)
  obtain ⟨C,e,hC⟩ := peak_split hpeak
  have hperm := hB.perm e
  have hlen := e.length_eq
  rw [List.length_cons] at hlen
  rw [M.peakValue_reorder e]
  exact (M.peakValue_holder (Model.allowed_ne_zero hperm.tail.allowed) hpeak.le).trans
    (point_bound (by linarith only [h.hD, h.hA]) hpeak.le (M.moments.nonneg _ _)
      (ih C (by omega) _ hperm hC).2)

theorem step (h : Regime g M D A) (hQ : g.Holds (p :: q :: B))
    (hmax : MomentInsertion.peak B ≤ q) (hp : q ≤ p) (ih : Short g M A B.length) :
    M.moments.E (q :: B) p ≤ target A (q :: B) p := by
  have hlarge := g.hZ.trans_le (hQ.tail.lower q (List.mem_cons_self ..))
  obtain ⟨hq, _, hθq⟩ := cutoff_spec theta_pos hlarge
  obtain ⟨hrlo,hrhalf,hrhi⟩ := order_bounds theta_pos theta_le_one hθq
  have hB := hQ.tail.tail
  have haxes := hB.allowed.axes (half_lt_fraction theta_pos)
  have hd := (hQ.perm (.swap ..)).tail
  have hmerge := hQ.merge hp hmax (r := RectangleEntropy.momentOrder q theta) (by omega) hrlo
  have hprefix : PrefixBounds M.moments B (RectangleEntropy.momentOrder q theta) A := by
    intro P d T e _
    obtain ⟨had,hd',hP⟩ := hmerge.sorted e
    exact (ih P hP d had hd').2
  have hsize := (h.bounds B hB.allowed _ hmax).1
  have hins := thirteen hprefix haxes hsize h.hD h.hA (by omega) hrhalf
  have heta := (h.bounds (q :: B) hQ.tail.allowed q (max_le le_rfl hmax)).2
  obtain ⟨H,S,Z,hsplit⟩ := h.split B q p hQ hmax hp
  exact induction_step hsplit h.hD h.hA hq hp theta_pos theta_le_one hθq
    (MomentInsertion.prod_pos B haxes) (h.bounds B hB.allowed p (hmax.trans hp)).1 heta
    (ih B le_rfl p hd (hmax.trans hp)).1 hins
    (fun _ hs => M.run_moment_mono (Model.allowed_ne_zero hB.allowed) (by omega) hs)
    (h.point hB ih)

theorem conclusion (h : Regime g M D A) (hQ : g.Holds (p :: Q))
    (hp : MomentInsertion.peak Q ≤ p) : M.moments.E Q p ≤ fast A p := by
  suffices ∀ n : ℕ, Short g M A n from (this Q.length Q le_rfl p hQ hp).2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hlen d hT hd
    obtain ⟨hsize, heta⟩ := h.bounds T hT.tail.allowed _ hd
    have hm := MomentInsertion.prod_pos T (hT.tail.allowed.axes (half_lt_fraction theta_pos))
    suffices hu : M.moments.E T d ≤ target A T d from
      ⟨hu, hu.trans (budget_fast hm heta h.hD h.hA hsize)⟩
    by_cases hnil : T = []
    · subst T
      exact (h.origin d (hT.lower d (List.mem_cons_self ..))).trans
        (budget_lower hm (eta_nonneg A []))
    have hpk : 1 < MomentInsertion.peak T := by
      obtain ⟨b,V,rfl⟩ := List.exists_cons_of_ne_nil hnil
      exact le_trans (hT.tail.allowed.axes (half_lt_fraction theta_pos) b (List.mem_cons_self ..))
        (le_max_left b _)
    obtain ⟨L,e,hmax⟩ := peak_split hpk
    have hlen' := e.length_eq
    rw [List.length_cons] at hlen'
    rw [moment_perm M.moments e, target_perm e]
    exact h.step (hT.perm (e.cons d)) hmax hd (ih L.length (by omega))

theorem cut_lower (h : Regime g M D A) (t : ℝ) (ht : 0 < t)
    (hB : g.Holds B) (hs : B.Pairwise (· ≥ ·)) :
    t/2 * Real.exp (-1) ≤ cut M.moments t B := by
  have hA : 0 ≤ A := by linarith only [h.hD, h.hA]
  have he := (h.bounds B hB.allowed _ le_rfl).2
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg he)) (by positivity : (0 : ℝ) ≤ t/2)) ?_
  clear he
  induction B with
  | nil => simp [cut, eta]
  | cons p B ih =>
    obtain ⟨hmax, hs'⟩ := List.pairwise_cons.mp hs
    have hle : MomentInsertion.peak B ≤ p := peak_le_of_forall
      (by have := hB.lower p (List.mem_cons_self ..); have := g.z_ge; omega) hmax
    have he : 1 + M.moments.E B p ≤ Real.exp (Real.exp (-A*p/20)) := by
      have hu : fast A p ≤ Real.exp (-A*p/20) :=
        Real.exp_le_exp.mpr (by linarith only [mul_nonneg hA (Nat.cast_nonneg p : (0:ℝ) ≤ _)])
      linarith only [h.conclusion hB hle, hu, Real.add_one_le_exp (Real.exp (-A*p/20))]
    rw [cut, eta_cons, neg_add, Real.exp_add, Real.exp_neg (Real.exp _), ← mul_assoc,
      ← div_eq_mul_inv]
    exact div_le_div₀ (cut_pos M.moments ht B).le (ih hB.tail hs')
      (by linarith only [M.moments.nonneg B p]) he

end Regime

end Unity.HeightUpper.Rough
end
