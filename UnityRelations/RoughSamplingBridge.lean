module

public import UnityRelations.RoughSample

@[expose] public section
namespace Unity.RoughSamplingBridge

open Finset Real BernoulliTail
open scoped BigOperators Classical
noncomputable section

variable {X Z A : Type*} [Fintype A]
  (g : X → Z → ℝ) (v : Z → A → ℝ)

def sampleVariance (d : ℝ) (T : Finset Z) (x : X) : ℝ := (∑ z ∈ T, g x z ^ 2)/d

def sampleValue (d : ℝ) (T : Finset Z) (x : X) (a : A) : ℝ :=
  (∑ z ∈ T, g x z * v z a)/d

theorem sampleVariance_nonneg {d : ℝ} (hd : 0 ≤ d) (T : Finset Z) (x : X) :
    0 ≤ sampleVariance g d T x := by
  unfold sampleVariance
  exact div_nonneg (sum_nonneg fun z _ => sq_nonneg _) hd

theorem good_sample (C : Finset X) (S : Finset Z) (hC : C.Nonempty) (hS : S.Nonempty)
    {d M H τ ε Λ β B : ℝ} (hd : 0 < d) (hD : d ≤ 1)
    (hM : 0 < M) (hH : 0 < H) (hτ : 0 < τ) (hε : 0 < ε) (hβ : 0 < β)
    (hg : ∀ x ∈ C, ∀ z ∈ S, |g x z| ≤ M)
    (hv : ∀ z ∈ S, ∀ a, |v z a| ≤ H)
    (hΛ₁ : Λ ≤ d * τ / (8 * M^2))
    (hΛ₂ : Λ ≤ d * ε^2 / (8 * H^2 * τ))
    (hΛ₃ : Λ ≤ d * ε / (2 * M * H))
    (hprob : (1+2*Fintype.card A)*exp (-Λ) ≤ β)
    (hcol : ∀ z ∈ S, ∑ x ∈ C, g x z ^ 2 ≤ B) :
    ∃ T ⊆ S, ∃ bad ⊆ C, ((T.card:ℝ) ≤ 4*d*S.card) ∧
      ((bad.card:ℝ) ≤ 4*β*C.card) ∧
      (∀ x ∈ C, x ∉ bad → sampleVariance g d T x ≤ τ → ∀ a,
        |sampleValue g v d T x a - ∑ z ∈ S, g x z*v z a| ≤ ε) ∧
      (∑ x ∈ C, sampleVariance g d T x) ≤ 4*S.card*B := by
  let _ : Nonempty ↥C := hC.to_subtype
  let _ : Nonempty ↥S := hS.to_subtype
  let γ : ↥C → ↥S → ℝ := fun x z => g x.val z.val
  let w : ↥S → A → ℝ := fun z => v z.val
  obtain ⟨z,hz,hbad⟩ := RoughSample.exists_good_sample d γ w hd hD τ ε β hβ
    (fun x => (RoughSample.bad_mass d γ w hd hD hM hH hτ hε
      (fun x z => hg x.val x.property z.val z.property)
      (fun z a => hv z.val z.property a) hΛ₁ hΛ₂ hΛ₃ x).trans hprob)
  let Ts : Finset ↥S := univ.filter (fun t => z t = true)
  let Bs : Finset ↥C := univ.filter (fun x => RoughSample.Bad d γ w τ ε z x)
  let T := Ts.map ⟨Subtype.val,Subtype.val_injective⟩
  let U := Bs.map ⟨Subtype.val,Subtype.val_injective⟩
  have hT : T ⊆ S := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    exact u.property
  have hU : U ⊆ C := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    exact u.property
  have hTS : ∀ f : Z → ℝ, ∑ t : ↥S, f t.val * bit (z t) = ∑ t ∈ T, f t := by
    intro f
    rw [sum_map]
    change _ = ∑ t ∈ Ts, f t.val
    rw [sum_filter]
    apply sum_congr rfl
    intro t _
    cases z t <;> simp [bit]
  have ht₁ : (T.card:ℝ) ≤ 4*d*S.card := by
    rw [card_map]
    simpa only [RoughSample.numberSelected,Fintype.card_coe,Ts] using hz
  have ht₂ : (U.card:ℝ) ≤ 4*β*C.card := by
    rw [card_map]
    simpa only [RoughSample.numberBad,Fintype.card_coe,Bs] using hbad
  refine ⟨T,hT,U,hU,ht₁,ht₂,?_,?_⟩
  · intro x hx hnb hvar a
    let xx : ↥C := ⟨x,hx⟩
    have hb : ¬ RoughSample.Bad d γ w τ ε z xx := by
      intro hu
      exact hnb (mem_map.mpr ⟨xx,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩)
    have hvv : RoughSample.varianceRead d γ z xx = sampleVariance g d T x := by
      unfold RoughSample.varianceRead sampleVariance
      exact congrArg (· / d) (hTS (fun t => g x t ^ 2))
    have hrr : RoughSample.read d γ w z xx a = sampleValue g v d T x a := by
      unfold RoughSample.read sampleValue
      exact congrArg (· / d) (hTS (fun t => g x t * v t a))
    have hf : RoughSample.forget γ w xx a = ∑ z ∈ S, g x z * v z a := by
      change (∑ z : ↥S, g x z.val * v z.val a) = _
      exact Finset.sum_coe_sort S (fun z => g x z * v z a)
    have hc : RoughSample.variance γ xx ≤ 2*τ := by
      by_contra! he
      exact hb (.inl ⟨he,hvv.symm ▸ hvar⟩)
    by_contra! h
    exact hb (.inr ⟨hc,a,by simpa only [hrr,hf] using h⟩)
  · have he : ∑ x ∈ C, sampleVariance g d T x = (∑ z ∈ T, ∑ x ∈ C, g x z ^ 2)/d := by
      simp only [sampleVariance,div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
    rw [he]
    have hB' : 0 ≤ B := by
      obtain ⟨s,hs⟩ := hS
      exact (sum_nonneg fun x _ => sq_nonneg (g x s)).trans (hcol s hs)
    calc
      _ ≤ (∑ _z ∈ T, B)/d := div_le_div_of_nonneg_right
        (sum_le_sum (fun z hz => hcol z (hT hz))) hd.le
      _ = (T.card:ℝ)*B/d := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (div_le_iff₀ hd).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right ht₁ hB'])

end
end Unity.RoughSamplingBridge
