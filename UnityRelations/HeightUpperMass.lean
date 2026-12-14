module

public import UnityRelations.HeightUpperEmbedding
public import UnityRelations.HeightUpperBlock
public import UnityRelations.HeightUpperParameters

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

open Unity.HeightUpper.Rough Unity.MomentInsertion Unity.MergedAxes

variable {H n p : ℕ} {M : Model} {e : Realisation n M} {r : ℝ}

theorem new_mass (h : Dom H e r) (hr : 0 ≤ r) (hn : 0 < n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) (A : Finset (Word ℤ)) (hA : ∀ s ∈ A, Block (n*p) s)
    (hnew : ∀ s ∈ A, ¬ On n s) :
    (∑ s ∈ A, r ^ cost H s) ≤ moment M.f p := by
  let S := slice hn hp
  let j : Fin p := ⟨0, hp.pos⟩
  have hrep (s : Word ℤ) (hs : s ∈ A) :
      ∃ x : M.G, e.emb x = (values coeff (row S s j)).sum :=
    e.covers _ (row_on S s j)
  choose! x hx using hrep
  have hne (z : M.G) (hz : z ∈ A.image x) : id z ≠ 0 := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    intro he
    exact (hA s hs).row_nonzero (hnew s hs) S hn hp hpn j
      ((hx s hs).symm.trans ((congrArg e.emb he).trans (map_zero _)))
  calc
    _ = ∑ z ∈ A.image x, ∑ s ∈ A with x s = z, r ^ cost H s :=
      (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem x) _).symm
    _ ≤ ∑ z ∈ A.image x, M.f z ^ p := by
      apply sum_le_sum
      intro z _
      rw [← Fintype.card_fin p, ← card_univ, ← prod_const]
      apply (row_mass H S _ (fun s hs => (hA s (mem_filter.mp hs).1).on) hr).trans
      apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg hr _)
      intro i _
      apply h
      intro u hu
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
      obtain ⟨hs, hz⟩ := mem_filter.mp hs
      have hb := hA s hs
      refine ⟨⟨row_on S s i, ?_, hb.row_free (hnew s hs) S i⟩,
        row_distinct S hb.on hb.unique i⟩
      rw [← hz, hx s hs]
      exact hb.row_equal S hn hp hpn i j
    _ ≤ _ := M.normal.sum_off hp.pos _ id Function.injective_id hne

private theorem cut_decreases (M : MomentInsertion.Moments) {t : ℝ} (ht : 0 < t)
    (B : List ℕ) (p : ℕ) : cut M t (p :: B) ≤ cut M t B := by
  rw [cut]
  exact div_le_self (cut_pos _ ht _).le (le_add_of_nonneg_right (M.nonneg B p))

theorem block_mass (b : Band) {g : Guard} {D A : ℝ} (h : Regime g b.M D A)
    {m : ℕ} (hsq : Squarefree m) {B : List ℕ} (hB : g.Holds B)
    (hs : B.Pairwise (· ≥ ·)) (hp : ∀ p ∈ B, p.Prime) (hd : B.prod ∣ m)
    (W : Finset (Word ℤ)) (hW : ∀ s ∈ W, Block B.prod s) :
    (∑ s ∈ W, cut b.M.moments (2 * rate b.K) B ^ cost b.H s) ≤ eta A B := by
  have ht : 0 < 2 * rate b.K := mul_pos (by norm_num) (rate_pos b.Kpos)
  induction B generalizing W with
  | nil =>
    have hzero : W = ∅ := eq_empty_iff_forall_notMem.mpr (fun s hs => not_one (hW s hs))
    simp [hzero, eta]
  | cons p B ih =>
    obtain ⟨hprime, hp'⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hmax, hs'⟩ := List.pairwise_cons.mp hs
    have hpk := peak_le_of_forall hprime.pos hmax
    rw [List.prod_cons, mul_comm] at hd
    have hdiv := (Nat.dvd_mul_right ..).trans hd
    have hpn := fresh_not_dvd hsq hprime hd
    have hprod : 0 < B.prod := List.prod_pos (fun q hq => (hp' q hq).pos)
    have hon (s : Word ℤ) (hmem : s ∈ W) : Block (B.prod*p) s := by
      simpa only [List.prod_cons, mul_comm p] using hW s hmem
    let U := W.filter (On B.prod)
    let V := W.filter (fun s => ¬ On B.prod s)
    have hU := ih hB.tail hs' hp' hdiv U (fun s hs =>
      (hon s (mem_filter.mp hs).1).restrict (mem_filter.mp hs).2)

    obtain ⟨e, he⟩ := on_axes b hsq B hp' hdiv
    have hV := new_mass he (cut_pos _ ht _).le hprod hprime hpn V
      (fun s hs => hon s (mem_filter.mp hs).1) (fun s hs => (mem_filter.mp hs).2)
    have h0 : 0 ∉ B := fun h => Nat.not_prime_zero (hp' _ h)
    have hm : moment (b.M.run B).f p ≤ Real.exp (-A*p/20) := by
      rw [← b.M.moments_E h0 hprime.pos]
      refine (h.conclusion hB hpk).trans (Real.exp_le_exp.mpr ?_)
      have hA : 0 ≤ A := by linarith only [h.hA, h.hD]
      linarith only [mul_nonneg hA (Nat.cast_nonneg p : (0:ℝ) ≤ _)]
    refine (sum_le_sum (fun s _ => pow_le_pow_left₀ (cut_pos _ ht _).le
      (cut_decreases b.M.moments ht B p) (cost b.H s))).trans ?_
    rw [← sum_filter_add_sum_filter_not W (On B.prod), eta_cons]
    exact add_le_add hU (hV.trans hm)

end Unity.HeightUpper.Scalar
end
