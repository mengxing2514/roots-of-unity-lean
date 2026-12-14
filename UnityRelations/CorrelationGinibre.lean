module

public import UnityRelations.CorrelationGrid

@[expose] public section

noncomputable section
namespace Unity.Correlation
open Finset
open scoped Classical
variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {t : ι → ℝ}

/-- Positivity of the product of an identical function of the sum and the
difference. No sign condition on the test function is necessary. -/
theorem square_nonneg (a : ι → G) (ht : ∀ l, 0 ≤ t l) (φ : G → ℝ)
    (hs : Summable (fun p : Config ι × Config ι =>
      weight t p.1 * weight t p.2 * (φ (value a p.1 + value a p.2) *
        φ (value a p.1 - value a p.2)))) :
    0 ≤ ∑' p : Config ι × Config ι,
      weight t p.1 * weight t p.2 * (φ (value a p.1 + value a p.2) *
        φ (value a p.1 - value a p.2)) := by
  rw [← (sampleEquiv ι).tsum_eq]
  refine le_of_le_of_eq ?_ ((sampleEquiv ι).summable_iff.mpr hs).tsum_sigma.symm
  apply tsum_nonneg
  intro s
  rw [tsum_fintype, Fintype.sum_prod_type]
  change 0 ≤ ∑ i : Row s, ∑ j : Row s, weight t (samples ⟨s,i,j⟩).1 *
    weight t (samples ⟨s,i,j⟩).2 * (φ (value a (samples ⟨s,i,j⟩).1 +
      value a (samples ⟨s,i,j⟩).2) * φ (value a (samples ⟨s,i,j⟩).1 -
        value a (samples ⟨s,i,j⟩).2))
  simp only [samples_weight, samples_add, samples_sub, ← mul_sum, ← sum_mul]
  have hw : 0 ≤ gridWeight t s := prod_nonneg fun i _ => pow_nonneg (ht i) _
  exact mul_nonneg hw (mul_self_nonneg _)

/-- Exchanging positive and negative multiplicities preserves the weight. -/
theorem F_neg (a : ι → G) (t : ι → ℝ) (x : G) : F a t (-x) = F a t x := by
  let e : Config ι ≃ Config ι := Equiv.piCongrRight (fun _ => Equiv.prodComm ℕ ℕ)
  unfold F
  rw [← e.tsum_eq]
  refine tsum_congr fun u => ?_
  have he : value a (e u) = - value a u := by
    unfold value
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (((u i).2 : ℤ) - (u i).1) • a i =
      -((((u i).1 : ℤ) - (u i).2) • a i)
    rw [← neg_smul, neg_sub]
  have hw : weight t (e u) = weight t u := by
    unfold weight
    exact prod_congr rfl fun i _ => congrArg (fun n : ℕ => t i ^ n) (add_comm _ _)
  simp only [he,hw,neg_inj]

/-- Injectivity of doubling is the only torsion hypothesis. -/
def Doubles (G : Type*) [AddCommGroup G] : Prop :=
  Function.Injective (fun x : G => x + x)

theorem doubles_of_torsionFree (G : Type*) [AddCommGroup G] [IsAddTorsionFree G] :
    Doubles G := by
  intro x y h
  exact eq_of_nsmul_eq_nsmul_of_addCommute (n := 2) (by decide)
    (AddCommute.all x y) (by simpa only [two_nsmul] using h)

private theorem pair_eq (hd : Doubles G) (p q x y : G) :
    (p+q = x+y ∧ p-q = x-y) ↔ (p=x ∧ q=y) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hp : p = x := by
      apply hd
      calc
        p+p = (p+q)+(p-q) := by rw [add_add_sub_cancel]
        _ = (x+y)+(x-y) := by rw [h₁,h₂]
        _ = x+x := by rw [add_add_sub_cancel]
    exact ⟨hp, add_left_cancel (hp ▸ h₁)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

private def delta (x p : G) : ℝ := if p = x then 1 else 0

private theorem hasSum_delta (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) (x y : G) :
    HasSum (fun p : Config ι × Config ι =>
      weight t p.1 * weight t p.2 *
        (delta (x+y) (value a p.1 + value a p.2) *
         delta (x-y) (value a p.1 - value a p.2))) (F a t x * F a t y) := by
  have h (u : G) := (summable_restrict (summable_weight ht hlt)
    (fun z => value a z = u)).hasSum
  have h0 (u : G) (z : Config ι) : 0 ≤ if value a z = u then weight t z else 0 := by
    split
    · exact weight_nonneg ht z
    · exact le_rfl
  refine (hasSum_pair (h x) (h y) (h0 x) (h0 y)).congr_fun fun p => ?_
  simp only [delta, ite_mul, mul_ite, zero_mul, mul_zero, mul_one, ← ite_and]
  simp only [(and_comm.trans (pair_eq hd (value a p.1) (value a p.2) x y)).trans and_comm]

/-- Discrete Ginibre inequality for a product of signed geometric series. -/
theorem ginibre (a : ι → G) (ht : ∀ i, 0 ≤ t i) (hlt : ∀ i, t i < 1)
    (hd : Doubles G) (x y : G) :
    2 * F a t x * F a t y ≤ (F a t (x+y) + F a t (x-y)) * F a t 0 := by
  have h₁ := hasSum_delta a ht hlt hd (x+y) 0
  have h₂ := hasSum_delta a ht hlt hd (x-y) 0
  have h₃ := hasSum_delta a ht hlt hd x y
  have h₄ := hasSum_delta a ht hlt hd x (-y)
  simp only [add_zero,sub_zero] at h₁ h₂
  simp only [← sub_eq_add_neg,sub_neg_eq_add,F_neg] at h₄
  let φ : G → ℝ := fun z => delta (x+y) z - delta (x-y) z
  have hh : HasSum (fun p : Config ι × Config ι =>
      weight t p.1 * weight t p.2 * (φ (value a p.1 + value a p.2) *
        φ (value a p.1 - value a p.2)))
      (F a t (x+y) * F a t 0 + F a t (x-y) * F a t 0 -
       (F a t x * F a t y + F a t x * F a t y)) := by
    refine ((h₁.add h₂).sub (h₃.add h₄)).congr_fun fun p => ?_
    dsimp only [φ]
    ring
  have h := square_nonneg a ht φ hh.summable
  rw [hh.tsum_eq] at h
  linarith

end Unity.Correlation
end
