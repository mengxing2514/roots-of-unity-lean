module

public import UnityRelations.RoughMiddleCode
public import UnityRelations.RoughRowCounting
public import UnityRelations.RoughRowBudget

@[expose] public section
namespace Unity.RoughCompression

open Finset Real CyclotomicBox QL QL.Euclid QL.ReverseMinkowski RoughMiddleData
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {P Q W PH PL PR : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype W] [DecidableEq W] [Fintype PH] [DecidableEq PH] [Fintype PL] [DecidableEq PL]
  [Fintype PR] [DecidableEq PR]
  (s : P → ℕ) (m : Q → ℕ) (n : PH → ℕ) (l : PL → ℕ) (k : PR → ℕ)

theorem encoding (eqg : RoughRowCounting.Grid n l k ≃ Z W s m)
    (A : Finset (Z W s m)) (F : Finset (C W s m)) (o : X W m)
    (j H : ℕ) (hj : 0 < j) (hH : 1 ≤ H)
    {Y B C₀ E₀ Cref d K₀ : ℝ} (hC₀ : 2000 ≤ C₀) (hY : C₀+15 ≤ Y)
    (hlog : max 2 (5*C₀) ≤ log Y) (hB : (log Y)^16 ≤ B) (hH₂ : (H:ℝ)^2 ≤ Y)
    (hA : (A.card:ℝ) ≤ j*exp B) (hE₀ : 0 ≤ E₀) (hE : E₀ ≤ Y)
    (hps : ∀ p, (Sum.elim s m p+1).Prime)
    (hcos : ∀ p q, p≠q → (Sum.elim s m p+1).Coprime (Sum.elim s m q+1))
    (hp : ∀ p, (Sum.elim k (Sum.elim l n) p+1).Prime)
    (hco : ∀ p q, p≠q → (Sum.elim k (Sum.elim l n) p+1).Coprime (Sum.elim k (Sum.elim l n) q+1))
    (hmid : ∀ p, RoughStageSize.smallCut Y B < (m p+1:ℕ))
    (hgram : (∏ p, (1+((m p:ℕ):ℝ)⁻¹)) ≤ E₀*B^2)
    (hsmall : (Fintype.card (Digits s):ℝ) ≤ exp (log 4 * RoughStageSize.rootSize B))
    (hF : ∀ c ∈ F, Proper s m c o ∧ (support s m c).card = j ∧
      support s m c ⊆ A ∧ (∀ z, |c z| ≤ (H:ℤ)))
    (hTotal : ∀ c ∈ F, RoughRowCounting.total n l k (c ∘ eqg) = 0)
    (hCorr : ∀ c d : C W s m,
      RoughRowCounting.read n l k (c ∘ eqg) = RoughRowCounting.read n l k (d ∘ eqg) →
      ∀ x, rowCorr s m c x = rowCorr s m d x)
    (hCref : 0 < Cref) (hRef : RoughReference.mass k ≤ Cref*log (Y*B)/B^2)
    (hd : 0 < d) (hstart : K₀ ≤ Y*B)
    (hDG : ∀ B Y H : ℝ, 1 ≤ B → 1 ≤ Y → H^2 ≤ Y → K₀ ≤ Y*B →
      ((Y*B)^2 ≤ d*(Y*B)^5) ∧
      π*H^2/(Y*B)^4 + rankGaussianConstant*exp B*exp (-π*(d*(Y*B)^5)^2/(200*(Y*B)^4)) ≤
        (π+rankGaussianConstant)/B^2)
    (hDet : ∀ U ≤ CyclotomicMixed.mixed n l, (d*(Y*B)^5)^latticeRank U ≤ covolume U) :
    ∃ G ⊆ F, ∃ (R : Type) (_ : Finite R) (enc : G → R) (next : R → Finset (Z W s m)),
      F.card ≤ 2*G.card ∧
      (Nat.card R:ℝ) ≤ exp ((j:ℝ)*((71+18*Cref+π+rankGaussianConstant)*log (Y*B)/B+
        70000*((H:ℝ)*log (Y*B)/RoughStageSize.smallCut Y B))) ∧
      (∀ c : G, support s m c.val ⊆ next (enc c)) ∧
      (∀ r, ((next r).card:ℝ) ≤ j*exp (B^(2/3:ℝ))) := by
  let K := Y*B
  let D := RoughStageSize.smallCut Y B
  have hY₀ : 0 < Y := by linarith
  have hY₁ : 1 ≤ Y := by linarith
  have hY₂ : 2 ≤ Y := by linarith
  have hLY : 2 ≤ log Y := (le_max_left _ _).trans hlog
  have hB₁ : 1 ≤ B := (one_le_pow₀ (by linarith : 1 ≤ log Y) (n:=16)).trans hB
  have hB₀ : 0 < B := by linarith
  have ⟨hK,hlogK,hlogKB⟩ := RoughCost.logarithms hY₀ hLY hB
  have hK₂ : 2 ≤ K := hY₂.trans (le_mul_of_one_le_right hY₀.le hB₁)
  have hKr : (H:ℝ) ≤ K := by
    have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hHY : (H:ℝ) ≤ Y := by
      nlinarith only [hH₂,mul_le_mul_of_nonneg_right hH₁ (show (0:ℝ)≤H by positivity)]
    exact hHY.trans (le_mul_of_one_le_right hY₀.le hB₁)
  let dig (z : Z W s m) : Digits k := (eqg.symm z).1
  obtain ⟨a,G,hG,hHalf,hcost⟩ := RoughReference.retain_half k dig F (support s m) j
    (show 0 < Cref*log K/B^2 by positivity) hRef hj (fun c hc => (hF c hc).2.1.le)
  let t := ⌊2*Cref*(j:ℝ)*log K/B^2⌋₊
  let Ref := RoughRecords.Packet A (Fin (2*H+1)) t
  have hCross (c : G) : (RoughReference.crossedSupport k dig A a c.val).card ≤ t := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [RoughReference.crossedSupport_card k dig A a c.val (support s m c.val)
      (fun z => by simp [support]) (hF c.val (hG c.property)).2.2.1]
    exact (hcost c.val c.property).trans_eq (by ring)
  let ref (c : G) : Ref :=
    RoughReference.packet k dig A a c.val H t (hF c.val (hG c.property)).2.2.2 (hCross c)
  let fibre (r : Ref) : Finset (C W s m) := G.filter (fun c => ∃ hc : c∈G, ref ⟨c,hc⟩ = r)
  let row (c : C W s m) : RoughRowCounting.Arr n l k := c ∘ eqg
  let Env := A.map eqg.symm.toEmbedding
  let rowRead (c : C W s m) := RoughRowCounting.read n l k (row c)
  let Mid (r : Ref) := (fibre r).image rowRead
  let family (r : Ref) (q : Mid r) := (fibre r).filter (fun c => rowRead c=q.val)
  have hmidNonempty (r : Ref) (q : Mid r) : (family r q).Nonempty := by
    obtain ⟨c,hc,hq⟩ := mem_image.mp q.property
    exact ⟨c,mem_filter.mpr ⟨hc,hq⟩⟩
  let rep (r : Ref) (q : Mid r) := (hmidNonempty r q).choose
  have hrep (r : Ref) (q : Mid r) : rep r q ∈ family r q :=
    (hmidNonempty r q).choose_spec
  have hfamily (r : Ref) (q : Mid r) {c : C W s m} (hc : c ∈ family r q) : c∈F :=
    hG (mem_filter.mp (mem_filter.mp hc).1).1
  have hrCard (c : C W s m) :
    (univ.filter (fun i => row c i≠0)).card = (support s m c).card := by
    have he := congrArg Finset.card (show
      (univ.filter (fun i => row c i≠0)).map eqg.toEmbedding = support s m c from by
        ext x
        rw [mem_map]
        constructor
        · rintro ⟨y,hy,rfl⟩
          simpa [row,support] using hy
        · intro hx
          exact ⟨eqg.symm x,by simpa [row,support] using hx,eqg.apply_symm_apply x⟩)
    rwa [card_map] at he
  have hsame (r : Ref) (c d' : C W s m) (hc : c∈fibre r) (hh : d'∈fibre r)
      (z : RoughRowCounting.Grid n l k) (hz : ∃ q, z.1 q = a q) : row c z = row d' z := by
    obtain ⟨hcG,hcK⟩ := (mem_filter.mp hc).2
    obtain ⟨hdG,hdK⟩ := (mem_filter.mp hh).2
    have hx : RoughReference.cross k a (dig (eqg z)) := by
      obtain ⟨q,hq⟩ := hz
      simpa [dig,RoughReference.cross] using (show ∃ p, a p = z.1 p from ⟨q,hq.symm⟩)
    by_cases hA₀ : eqg z ∈ A
    · have h₁ := RoughReference.packet_decode (n := k) (dig := dig)
        (hF c (hG hcG)).2.2.2 (hCross ⟨c,hcG⟩) (x := ⟨eqg z,hA₀⟩) hx
      have h₂ := RoughReference.packet_decode (n := k) (dig := dig)
        (hF d' (hG hdG)).2.2.2 (hCross ⟨d',hdG⟩) (x := ⟨eqg z,hA₀⟩) hx
      change RoughReference.decode (ref ⟨c,hcG⟩) _ = _ at h₁
      change RoughReference.decode (ref ⟨d',hdG⟩) _ = _ at h₂
      rw [hcK] at h₁
      rw [hdK] at h₂
      exact h₁.symm.trans h₂
    · have h₁ : c (eqg z)=0 := by
        by_contra h
        exact hA₀ ((hF c (hG hcG)).2.2.1 (mem_filter.mpr ⟨mem_univ _,h⟩))
      have h₂ : d' (eqg z)=0 := by
        by_contra h
        exact hA₀ ((hF d' (hG hdG)).2.2.1 (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact h₁.trans h₂.symm
  have hReadCost (r : Ref) : (Nat.card (Mid r):ℝ) ≤
      exp ((j:ℝ)*(π+rankGaussianConstant)/B^2) := by
    let J := (fibre r).image row
    have hJ (c : RoughRowCounting.Arr n l k) (hc : c∈J) :
        RoughRowCounting.total n l k c = 0 ∧
        (univ.filter (fun i => c i ≠ 0)).card = j ∧
        (∀ i, c i ≠ 0 → i ∈ Env) ∧ (∀ i, |(c i:ℝ)| ≤ H) := by
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
      have bF := hG (mem_filter.mp hb).1
      refine ⟨hTotal b bF,(hrCard b).trans (hF b bF).2.1,?_,?_⟩
      · intro i hi
        exact mem_map.mpr ⟨eqg i,(hF b bF).2.2.1 (mem_filter.mpr ⟨mem_univ _,hi⟩),eqg.symm_apply_apply i⟩
      · intro i
        exact_mod_cast (hF b bF).2.2.2 (eqg i)
    have hEq : ∀ c∈J, ∀ b∈J, ∀ z i u, (∃ q, z q=a q) → c (z,i,u)=b (z,i,u) := by
      intro c hc b hb z i u hz
      obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
      obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
      exact hsame r c' b' hc' hb' (z,i,u) hz
    obtain ⟨hsa,hGau⟩ := hDG B Y H hB₁ hY₁ hH₂ hstart
    have hh := RoughRowCounting.count_reads n l k a hp hco
      (show 0 < d*K^5 by positivity) (show 0<K^2 by positivity) hsa hDet Env J j hJ hEq
    rw [show J.image (RoughRowCounting.read n l k) = Mid r from image_image] at hh
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    refine hh.trans (exp_le_exp.mpr ?_)
    have hcEnv : (Env.card:ℝ) ≤ j*exp B := by simpa [Env] using hA
    have hg : 0 ≤ rankGaussianConstant := RoughRowCounting.rankGaussian_nonneg
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcEnv hg)
      (exp_pos _).le)).trans ?_
    have ee : (j:ℝ)*(π * (H:ℝ)^2/K^4 + rankGaussianConstant*exp B*
        exp (-π*(d*K^5)^2/(200*K^4))) =
      π * ((H:ℝ)^2*j)/(K^2)^2+rankGaussianConstant*(j*exp B)*
        exp (-π*(d*K^5)^2/(200*(K^2)^2)) := by ring
    rw [← ee]
    rw [show ((j:ℝ)*(π+rankGaussianConstant)/B^2) = j*((π+rankGaussianConstant)/B^2) by ring]
    exact mul_le_mul_of_nonneg_left hGau (by positivity)
  have mids (r : Ref) (q : Mid r) :
      ∃ (T : Type) (_ : Finite T) (enc : family r q → T) (next : T → Finset (Z W s m)),
        (Nat.card T:ℝ) ≤ exp ((j:ℝ)*(70*(log K/B)+70000*(H*log K/D))) ∧
        (∀ c : family r q, support s m c.val ⊆ next (enc c)) ∧
        ∀ t, ((next t).card:ℝ) ≤ j*exp (B^(2/3:ℝ)) := by
    apply RoughMiddleCode.encoding s m A (family r q) (rowCorr s m (rep r q)) o j H hj hH
      hC₀ hY hlog hB hH₂ hA hE₀ hE hps hcos hmid hgram hsmall
    intro c hc
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hF c (hfamily r q hc)
    refine ⟨h₁,h₂,h₃,h₄,hCorr (rep r q) c ?_⟩
    exact ((mem_filter.mp (hrep r q)).2).trans ((mem_filter.mp hc).2).symm
  choose T hT enc nxt hTC hTS hTN using mids
  let : ∀ (r : Ref) (q : Mid r), Finite (T r q) := hT
  let R := Σ r : Ref, Σ q : Mid r, T r q
  have hfib (c : G) : c.val ∈ fibre (ref c) := mem_filter.mpr ⟨c.property,c.property,rfl⟩
  let q (c : G) : Mid (ref c) := ⟨rowRead c.val,mem_image_of_mem _ (hfib c)⟩
  let Key (c : G) : R := ⟨ref c,q c, enc (ref c) (q c) ⟨c.val,mem_filter.mpr ⟨hfib c,rfl⟩⟩⟩
  let next (r : R) := nxt r.1 r.2.1 r.2.2
  have hAlpha : (Fintype.card (Fin (2*H+1)):ℝ) ≤ K^3 := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
    have hKK : (4:ℝ) ≤ K^2 := by nlinarith only [hK₂,sq_nonneg (K-2)]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hKr,mul_le_mul_of_nonneg_right hKK hK.le,hK₂]
  have hRefCard : (Nat.card Ref:ℝ) ≤ exp ((j:ℝ)*(1+18*Cref)*(log K/B)) := by
    refine (RoughCost.sparse_packet (n := j) (d := 3) (c := 2*Cref) hB₁ hK hlogK hlogKB
      (by positivity) (by simp) hAlpha (by simpa only [Fintype.card_coe] using hA)
      (Nat.floor_le (by positivity))).trans_eq ?_
    congr 1
    push_cast
    ring
  have hCount := RoughCompose.sigma_bound_exp hRefCard (fun r =>
    RoughCompose.sigma_bound_exp (hReadCost r) (hTC r))
  refine ⟨G,hG,R,inferInstance,Key,next,hHalf,hCount.trans (exp_le_exp.mpr ?_),?_,?_⟩
  · have h₀ : 0 ≤ π+rankGaussianConstant := add_nonneg Real.pi_pos.le RoughRowCounting.rankGaussian_nonneg
    have h := (show (1:ℝ) ≤ log K*B from one_le_mul_of_one_le_of_one_le hlogK hB₁)
    have h' : (1:ℝ)/B^2 ≤ log K/B := (div_le_div_iff₀ (by positivity) hB₀).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left h hB₀.le])
    have h'' := mul_le_mul_of_nonneg_left h' (show (0:ℝ)≤(j:ℝ)*(π+rankGaussianConstant) by positivity)
    simp only [div_eq_mul_inv,one_mul] at h'' ⊢
    nlinarith only [h'']
  · intro c
    exact hTS (ref c) (q c) ⟨c.val,mem_filter.mpr ⟨hfib c,rfl⟩⟩
  · intro r
    exact hTN r.1 r.2.1 r.2.2

end
end Unity.RoughCompression
