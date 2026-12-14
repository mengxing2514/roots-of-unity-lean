module

public import UnityRelations.RoughMiddleData
public import UnityRelations.RoughForestAssembly

@[expose] public section
namespace Unity.RoughMiddleRecover

open Finset Real CyclotomicBox RoughEmbedding RoughMiddleData RoughGeometry RoughLocalized
open scoped BigOperators Classical InnerProductSpace
noncomputable section

variable {P Q W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype W] [DecidableEq W] (s : P → ℕ) (m : Q → ℕ)
  [PseudoMetricSpace (X W m)]

def farWeight (r : ℝ) (x : X W m) (z : Z W s m) : ℝ :=
  if r < dist x z.1 then RoughLocalized.entry m x z.1 else 0

def featureAt (c : C W s m) (z : Z W s m) (a : RoughEmbedding.J s) : ℝ :=
  (c z:ℝ) * feature s (fun b => CyclotomicConjugates.valueAt s b z.2) a

def sampledVector (r δ : ℝ) (c : C W s m) (T : Finset (Z W s m)) (x : X W m) : V s :=
  encode s (RoughSamplingBridge.sampleValue (farWeight s m r) (featureAt s m c) δ T x)

def sampledVariance (r δ : ℝ) (T : Finset (Z W s m)) (x : X W m) : ℝ :=
  RoughSamplingBridge.sampleVariance (farWeight s m r) δ T x

def publicSet (Y bad : Finset (X W m)) (o : X W m) (r δ τ ε : ℝ)
    (T : Finset (Z W s m)) (c : C W s m) (b : X W m → V s) : Finset (X W m) :=
  RoughPublic.publicNodes Y bad o b (sampledVector s m r δ c T)
    (sampledVariance s m r δ T) τ ε

omit [DecidableEq Q] [Fintype W] in
theorem publicSet_eq (Y bad : Finset (X W m)) (o : X W m) (r δ τ ε : ℝ)
    (T : Finset (Z W s m)) (c d : C W s m) (b : X W m → V s) (hcfg : ∀ z∈T, c z=d z) :
    publicSet s m Y bad o r δ τ ε T c b = publicSet s m Y bad o r δ τ ε T d b := by
  have h (x : X W m) : sampledVector s m r δ c T x=sampledVector s m r δ d T x := by
    unfold sampledVector
    apply congrArg (encode s)
    funext a
    unfold RoughSamplingBridge.sampleValue
    apply congrArg (· / δ)
    exact sum_congr rfl (fun z hz => by simp [featureAt,hcfg z hz])
  simp only [publicSet,funext h]

theorem exact_far (c : C W s m) (r : ℝ) (x : X W m) :
    encode s (fun a => ∑ z ∈ support s m c, farWeight s m r x z * featureAt s m c z a) =
      corr (RoughLocalized.entry m) (rowVector s m c) (RoughPublic.far (occupied s m c) r x) x := by
  have he : (fun a => ∑ z ∈ support s m c, farWeight s m r x z * featureAt s m c z a) =
      ∑ z ∈ support s m c, (farWeight s m r x z*(c z:ℝ)) •
        (fun a => feature s (fun b => CyclotomicConjugates.valueAt s b z.2) a) := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,featureAt]
    exact sum_congr rfl fun z _ => by ring
  rw [he,map_sum]
  simp only [map_smul]
  rw [corr,weighted_vector]
  rw [sum_filter]
  apply sum_congr rfl
  intro z hz
  have hz' : z.1∈occupied s m c := mem_image_of_mem Prod.fst hz
  by_cases h : r < dist x z.1
  · simp [RoughPublic.far,h,hz',farWeight]
    rfl
  · simp [RoughPublic.far,h,hz',farWeight]

theorem exists_public (c : C W s m) (o : X W m) (Y : Finset (X W m))
    (hY : Y.Nonempty) (hS : (support s m c).Nonempty) (hSY : occupied s m c ⊆ Y)
    (b : X W m → V s) (hb : ∀ x ∈ Y, b x = rowCorr s m c x)
    (hn : ∀ p, 0 < s p)
    {r δ H τ ε Λ β cap Qb : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hH : 0 < H) (hτ : 0 < τ) (hε : 0 < ε) (hβ : 0 < β) (hcap : 0 < cap)
    (hc : ∀ z, |(c z:ℝ)| ≤ H)
    (hg : ∀ x y : X W m, r < dist x y → |RoughLocalized.entry m x y| ≤ cap)
    (hΛ₁ : Λ ≤ δ * τ / (8 * cap^2))
    (hΛ₂ : Λ ≤ δ * (ε/2)^2/(8*H^2*τ))
    (hΛ₃ : Λ ≤ δ * ε/(4*cap*H))
    (hprob : (1+2*Fintype.card (RoughEmbedding.J s))*exp (-Λ) ≤ β)
    (hcol : ∀ y : X W m, ∑ x ∈ Y, RoughLocalized.entry m x y ^ 2 ≤ Qb)
    (D : ℕ) (hball : ∀ y : X W m, (Y.filter (fun x => dist y x ≤ r)).card ≤ D) :
    ∃ T ⊆ support s m c, ∃ bad ⊆ Y,
      (T.card : ℝ) ≤ 4*δ*(support s m c).card ∧ (bad.card:ℝ) ≤ 4*β*Y.card ∧
      let U := publicSet s m Y bad o r δ τ ε T c b
      o ∈ U ∧
      (U.card:ℝ) ≤ 1+bad.card+(4*(support s m c).card*Qb)/τ+(support s m c).card*D ∧
      ∀ x ∈ occupied s m c, x ∉ U →
        ‖corr (RoughLocalized.entry m) (rowVector s m c)
          (CentreCover.near (occupied s m c) r x) x‖ ≤ 3*ε := by
  let A := RoughEmbedding.J s
  let : Nonempty A := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_prod]
    exact Nat.mul_pos (RoughEmbedding.card_pos s hn) (by decide))
  have hfg (x : X W m) (z : Z W s m) : |farWeight s m r x z| ≤ cap := by
    unfold farWeight
    split
    · exact hg _ _ ‹_›
    · simpa using hcap.le
  have hvc (z : Z W s m) (a : A) : |featureAt s m c z a| ≤ H := by
    unfold featureAt
    rw [abs_mul]
    have h := feature_abs s (fun b => CyclotomicConjugates.valueAt s b z.2) a
    rw [CyclotomicGram.valueAt_norm] at h
    exact (mul_le_mul (hc z) h (abs_nonneg _) hH.le).trans_eq (mul_one _)
  have hfer (z : Z W s m) : ∑ x ∈ Y, farWeight s m r x z ^ 2 ≤ Qb := by
    apply le_trans (sum_le_sum (g := fun x => RoughLocalized.entry m x z.1 ^ 2) ?_) (hcol z.1)
    intro x _
    unfold farWeight
    split
    · rfl
    · simpa using sq_nonneg (RoughLocalized.entry m x z.1)
  obtain ⟨T,hT,bad,hdB,hTn,hbn,happrox,hvar⟩ := RoughSamplingBridge.good_sample
    (farWeight s m r) (featureAt s m c) Y (support s m c) hY hS hd hd₁ hcap hH hτ
    (by positivity : 0 < ε/2) hβ (fun x _ z _ => hfg x z) (fun z _ a => hvc z a)
    hΛ₁ hΛ₂ (by convert hΛ₃ using 1; field_simp; ring) hprob (fun z _ => hfer z)
  let U := publicSet s m Y bad o r δ τ ε T c b
  have hh (x : X W m) (hx : x∈Y) (hnb : x∉bad) (hV : sampledVariance s m r δ T x ≤ τ) :
      ‖sampledVector s m r δ c T x-corr (RoughLocalized.entry m) (rowVector s m c)
        (RoughPublic.far (occupied s m c) r x) x‖ ≤ ε := by
    rw [← exact_far s m c r x,sampledVector,← map_sub]
    exact encode_small s hn hε.le _ (happrox x hx hnb hV)
  have hbb (x : X W m) (hx : x∈Y) :
      b x = corr (RoughLocalized.entry m) (rowVector s m c) (occupied s m c) x :=
    (hb x hx).trans (rowCorr_eq s m c x)
  have hb₀ : (U.card:ℝ) ≤ 1+bad.card+
      (∑ x ∈ Y, sampledVariance s m r δ T x)/τ + (occupied s m c).card*D :=
    RoughPublic.public_count Y (occupied s m c) bad o r (RoughLocalized.entry m)
      (rowVector s m c) b (sampledVector s m r δ c T) (sampledVariance s m r δ T)
      τ ε hε.le hτ hbb hh (fun x _ => RoughSamplingBridge.sampleVariance_nonneg _ hd.le _ _) D
      (fun y _ => hball y)
  refine ⟨T,hT,bad,hdB,hTn,hbn,RoughPublic.anchor_mem ..,?_,?_⟩
  · exact hb₀.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hvar hτ.le))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_image_le (s := support s m c) (f := Prod.fst))) (by positivity)))
  · intro x hx hU
    exact RoughPublic.small_near Y (occupied s m c) bad o r (RoughLocalized.entry m) (rowVector s m c)
      b (sampledVector s m r δ c T) (sampledVariance s m r δ T) τ ε hbb hh x (hSY hx) hU

end
end Unity.RoughMiddleRecover
