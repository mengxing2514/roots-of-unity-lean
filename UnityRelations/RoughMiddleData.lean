module

public import UnityRelations.RoughCorrelations
public import UnityRelations.RoughLocalized
public import UnityRelations.RoughSamplingBridge
public import UnityRelations.RoughPublic

@[expose] public section
namespace Unity.RoughMiddleData

open Finset Real CyclotomicBox CyclotomicGram RoughEmbedding RoughCorrelations RoughGeometry RoughLocalized
open scoped BigOperators Classical InnerProductSpace
noncomputable section

abbrev X {Q : Type} (W : Type) (m : Q → ℕ) := Position (W := W) m
abbrev Z {P Q : Type} (W : Type) (s : P → ℕ) (m : Q → ℕ) := X W m × Digits s
abbrev C {P Q : Type} (W : Type) (s : P → ℕ) (m : Q → ℕ) := Z W s m → ℤ

variable {P Q W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype W] [DecidableEq W] (s : P → ℕ) (m : Q → ℕ)

def support (c : C W s m) : Finset (Z W s m) := univ.filter (fun a => c a ≠ 0)

def occupied (c : C W s m) : Finset (X W m) := (support s m c).image Prod.fst

def weight (c : C W s m) (x : X W m) : ℝ :=
  ((support s m c).filter (fun z => z.1=x)).card

def rowVector (c : C W s m) (x : X W m) : V s := vector s (fun a => c (x,a))

def rowCorr (c : C W s m) (x : X W m) : V s :=
  corrAll s m (fun y a => c ((x.1,y),a)) x.2

def mask (c : C W s m) (w : W) (F : Finset (Digits m)) : Coef s m :=
  fun x a => if x ∈ F then c ((w,x),a) else 0

def Proper (c : C W s m) (o : X W m) : Prop :=
  ∀ w : W, ∀ F : Finset (Digits m), (∃ x ∈ F, (w,x) ∈ occupied s m c) →
    (w ≠ o.1 ∨ o.2 ∉ F) →
    PrimeCycle.total (Sum.elim s m)
      (CyclotomicProduct.split s m (fun a x => mask s m c w F x a)) ≠ 0

theorem mem_occ {c : C W s m} {x : X W m} :
    x ∈ occupied s m c ↔ ∃ a : Digits s, c (x,a) ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨⟨y,a⟩,hy,hxy⟩ := mem_image.mp hx
    change y=x at hxy
    subst y
    exact ⟨a,(mem_filter.mp hy).2⟩
  · rintro ⟨a,ha⟩
    exact mem_image.mpr ⟨(x,a),mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem weight_sum (c : C W s m) :
    ∑ x ∈ occupied s m c, weight s m c x = (support s m c).card := by
  unfold weight occupied
  have h := sum_fiberwise_of_maps_to (s := support s m c) (t := (support s m c).image Prod.fst)
    (fun z hz => mem_image_of_mem Prod.fst hz) (fun _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using h

theorem rowVector_zero (c : C W s m) (x : X W m) (hx : x ∉ occupied s m c) :
    rowVector s m c x = 0 := by
  have h (a : Digits s) : c (x,a)=0 := by
    by_contra he
    exact hx ((mem_occ s m).mpr ⟨a,he⟩)
  simp [rowVector,vector,h]

theorem rowVector_norm (hs : ∀ p, 0 < s p) (c : C W s m) (x : X W m) {H : ℝ}
    (_hH : 0 ≤ H) (h : ∀ z, |(c z:ℝ)| ≤ H) : ‖rowVector s m c x‖ ≤ H*weight s m c x := by
  let B : Finset (Digits s) := univ.filter (fun a => c (x,a) ≠ 0)
  have hB : B.card = ((support s m c).filter (fun z => z.1=x)).card := by
    let f : Digits s ↪ Z W s m := ⟨fun a => (x,a),fun _ _ he => congrArg Prod.snd he⟩
    have he : B.map f = (support s m c).filter (fun z => z.1=x) := by
      ext ⟨y,a⟩
      constructor
      · rintro h'
        obtain ⟨t,ht,ht'⟩ := mem_map.mp h'
        change (x,t) = (y,a) at ht'
        cases ht'
        simp [support,(mem_filter.mp ht).2]
      · intro h'
        obtain ⟨ht,ha⟩ := mem_filter.mp h'
        change y=x at ha
        subst y
        exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩,rfl⟩
    rw [← he,card_map]
  have he : rowVector s m c x = ∑ a ∈ B, (c (x,a):ℝ) • atom s a := by
    unfold rowVector vector
    rw [sum_filter]
    exact sum_congr rfl fun a _ => by by_cases ha : c (x,a)=0 <;> simp [ha]
  rw [he,weight,← hB]
  calc
    _ ≤ ∑ a ∈ B, ‖(c (x,a):ℝ) • atom s a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ B, H := sum_le_sum fun a _ => by
      simpa only [norm_smul,Real.norm_eq_abs,atom_norm s hs,mul_one] using h (x,a)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem rowCorr_eq (c : C W s m) (x : X W m) :
    rowCorr s m c x = corr (RoughLocalized.entry m) (rowVector s m c) (occupied s m c) x := by
  have hz : (∑ y : X W m, RoughLocalized.entry m x y • rowVector s m c y) =
      ∑ y ∈ occupied s m c, RoughLocalized.entry m x y • rowVector s m c y := by
    exact (sum_subset (subset_univ _) (fun y _ hy => by rw [rowVector_zero s m c y hy,smul_zero])).symm
  rw [corr,← hz,Fintype.sum_prod_type]
  change (∑ y : Digits m, gram m x.2 y • rowVector s m c (x.1,y)) =
    ∑ w : W, ∑ y : Digits m, RoughLocalized.entry m x (w,y) • rowVector s m c (w,y)
  have he (w : W) : (∑ y : Digits m, RoughLocalized.entry m x (w,y) • rowVector s m c (w,y)) =
      if w=x.1 then ∑ y : Digits m, gram m x.2 y • rowVector s m c (x.1,y) else 0 := by
    by_cases hw : w=x.1
    · subst w; simp [RoughLocalized.entry]
    · simp [RoughLocalized.entry,hw,Ne.symm hw]
  simp only [he]
  simp

theorem rowVector_lower {c : C W s m} {o x : X W m}
    (hs : ∀ p, (s p+1).Prime) (hcS : ∀ p q, p≠q → (s p+1).Coprime (s q+1))
    (hproper : Proper s m c o) (hx : x ∈ occupied s m c) (ho : x ≠ o) :
    1 ≤ ‖rowVector s m c x‖ := by
  apply vector_lower s hs hcS
  intro hzero
  have h := hproper x.1 {x.2} ⟨x.2,mem_singleton_self _,hx⟩ (by
    by_cases he : x.1=o.1
    · right
      intro h
      exact ho (Prod.ext he (mem_singleton.mp h).symm)
    · exact .inl he)
  apply h
  rw [CyclotomicProduct.total_split,Finset.sum_comm]
  have he (y : Digits m) : (∑ a, (mask s m c x.1 {x.2} y a:ℂ) *
      (PrimeCycle.value s a * PrimeCycle.value m y)) =
      if y=x.2 then PrimeCycle.total s (fun a => c (x,a))*PrimeCycle.value m y else 0 := by
    by_cases hh : y=x.2
    · subst y
      simp only [mask,mem_singleton_self,ite_true,PrimeCycle.total,Finset.sum_mul,mul_assoc]
    · simp [mask,hh]
  simp [he,hzero]

theorem weighted_vector (c : C W s m) (F : Finset (X W m)) (f : X W m → ℝ) :
    (∑ x ∈ F, f x • rowVector s m c x) =
    ∑ z ∈ (support s m c).filter (fun z => z.1∈F),
      (f z.1 * (c z:ℝ)) • atom s z.2 := by
  let T := (support s m c).filter (fun z => z.1∈F)
  rw [← sum_fiberwise_of_maps_to (s := T) (t := F)
    (fun z hz => (mem_filter.mp hz).2)]
  apply sum_congr rfl
  intro x hx
  let e : Digits s ↪ Z W s m := ⟨fun a => (x,a),fun _ _ h => congrArg Prod.snd h⟩
  let A : Finset (Digits s) := univ.filter (fun a => c (x,a) ≠ 0)
  have he : T.filter (fun z => z.1=x) = A.map e := by
    ext ⟨y,a⟩
    constructor
    · intro hz
      obtain ⟨ht,hy⟩ := mem_filter.mp hz
      change y=x at hy
      subst y
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp ht).1).2⟩,rfl⟩
    · intro hz
      obtain ⟨a',ha,hh⟩ := mem_map.mp hz
      change (x,a')=(y,a) at hh
      cases hh
      simp [T,support,hx,(mem_filter.mp ha).2]
  rw [he,sum_map,rowVector,vector,smul_sum,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : c (x,a)=0
  · simp [ha]
  · rw [ite_eq_left ha]
    change f x • (c (x,a):ℝ) • atom s a = (f x*(c (x,a):ℝ)) • atom s a
    rw [mul_smul]

theorem component_energy (c : C W s m) {o : X W m}
    (hProper : Proper s m c o)
    (hs : ∀ p, 0 < s p) (hm : ∀ p, 0 < m p)
    (hp : ∀ p, (Sum.elim s m p+1).Prime)
    (hco : ∀ p q, p≠q → (Sum.elim s m p+1).Coprime (Sum.elim s m q+1))
    (F : Finset (X W m)) (hF : F.Nonempty) (hFo : o ∉ F) (hFX : F ⊆ occupied s m c)
    (w : W) (hrow : ∀ x ∈ F, x.1=w) :
    1 ≤ ∑ x ∈ F, ‖rowVector s m c x‖ *
      ‖corr (RoughLocalized.entry m) (rowVector s m c) F x‖ := by
  let S := F.image Prod.snd
  let d := mask s m c w S
  have he (x : Digits m) : (w,x) ∈ F ↔ x∈S := by
    constructor
    · exact fun h => mem_image_of_mem Prod.snd h
    · rintro h
      obtain ⟨y,hy,hy'⟩ := mem_image.mp h
      have hpair : y=(w,x) := Prod.ext (hrow y hy) hy'
      exact hpair ▸ hy
  have h₀ : (w ≠ o.1 ∨ o.2 ∉ S) := by
    by_cases h : w=o.1
    · right
      intro hm
      have hpair : (w,o.2)=o := Prod.ext h rfl
      exact hFo (hpair ▸ (he o.2).mpr hm)
    · exact .inl h
  have hNZ := hProper w S (by
    obtain ⟨x,hx⟩ := hF
    have hpair : x = (w,x.2) := Prod.ext (hrow x hx) rfl
    exact ⟨x.2,mem_image_of_mem _ hx,hpair ▸ hFX hx⟩) h₀
  have hv := vector_lower (Sum.elim s m) hp hco hNZ
  have hsquare : 1 ≤ ‖vector (Sum.elim s m)
      (CyclotomicProduct.split s m (fun a x => d x a))‖^2 := by
    nlinarith only [(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hv]
  rw [joint_energy s m hs hm] at hsquare
  have actual (x : Digits m) (hx : x∈S) : locVec s m d x = rowVector s m c (w,x) := by
    unfold locVec rowVector d mask
    congr
    funext a
    simp [hx]
  have vanish (x : Digits m) (hx : x∉S) : locVec s m d x = 0 := by
    simp [d,mask,locVec,vector,hx]
  have hind : Set.InjOn (Prod.snd : X W m → Digits m) (↑F : Set (X W m)) := by
    intro x hx y hy h
    exact Prod.ext ((hrow _ hx).trans (hrow _ hy).symm) h
  have hcorr (x : X W m) (hx : x∈F) :
      corrAll s m d x.2 = corr (RoughLocalized.entry m) (rowVector s m c) F x := by
    have hsum : ∑ y : Digits m, gram m x.2 y • locVec s m d y =
        ∑ y ∈ S, gram m x.2 y • locVec s m d y :=
      (sum_subset (subset_univ _) (fun y _ hy => by rw [vanish y hy,smul_zero])).symm
    rw [corr,corrAll,hsum,show S = F.image Prod.snd from rfl,sum_image hind]
    apply sum_congr rfl
    intro y hy
    rw [actual y.2 (mem_image_of_mem _ hy)]
    have he : x.1=y.1 := (hrow _ hx).trans (hrow _ hy).symm
    have hyp : (w,y.2)=y := Prod.ext (hrow _ hy).symm rfl
    simp [RoughLocalized.entry,he,hyp]
  have hsum : (∑ x : Digits m, ⟪locVec s m d x, corrAll s m d x⟫_ℝ) =
      ∑ x ∈ S, ⟪locVec s m d x, corrAll s m d x⟫_ℝ :=
    (sum_subset (subset_univ _) (fun y _ hy => by simp [vanish y hy])).symm
  rw [hsum,show S = F.image Prod.snd from rfl,sum_image hind] at hsquare
  refine hsquare.trans (sum_le_sum (fun x hx => ?_))
  rw [actual x.2 (mem_image_of_mem _ hx),hcorr x hx,← hrow x hx,Prod.eta]
  exact real_inner_le_norm _ _

end
end Unity.RoughMiddleData
