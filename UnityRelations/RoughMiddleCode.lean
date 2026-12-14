module

public import UnityRelations.RoughRecoveredForest
public import UnityRelations.RoughStageSize
public import UnityRelations.RoughPackets
public import UnityRelations.RoughCompose
public import UnityRelations.RoughCodeFinite

@[expose] public section
namespace Unity.RoughMiddleCode

open Finset Real CyclotomicBox RoughMiddleData RoughMiddleRecover RoughRecoveredForest RoughStageSize RoughLocalized
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

private theorem prod_cost {A B : Type} [Finite A] [Finite B] {a b : ℝ}
    (ha : (Nat.card A:ℝ) ≤ exp a) (hb : (Nat.card B:ℝ) ≤ exp b) :
    (Nat.card (A×B):ℝ) ≤ exp (a+b) := by
  rw [Nat.card_prod,Nat.cast_mul,exp_add]
  exact mul_le_mul ha hb (by positivity) (exp_pos _).le

variable {P Q W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype W] [DecidableEq W] (s : P → ℕ) (m : Q → ℕ)

theorem encoding (A : Finset (Z W s m)) (F : Finset (C W s m)) (b : X W m → RoughEmbedding.V s)
    (o : X W m) (j H : ℕ) (hj : 0 < j) (hH : 1 ≤ H)
    {Y B C₀ E₀ : ℝ} (hC₀ : 2000 ≤ C₀) (hY : C₀+15 ≤ Y)
    (hlog : max 2 (5*C₀) ≤ log Y) (hB : (log Y)^16 ≤ B) (hH₂ : (H:ℝ)^2 ≤ Y)
    (hA : (A.card:ℝ) ≤ j*exp B) (hE₀ : 0 ≤ E₀) (hE : E₀ ≤ Y)
    (hp : ∀ p, (Sum.elim s m p+1).Prime)
    (hco : ∀ p q, p ≠ q → (Sum.elim s m p+1).Coprime (Sum.elim s m q+1))
    (hmid : ∀ p, smallCut Y B < (m p+1:ℕ))
    (hgram : (∏ p, (1+((m p:ℕ):ℝ)⁻¹)) ≤ E₀*B^2)
    (hsmall : (Fintype.card (Digits s):ℝ) ≤ exp (log 4 * rootSize B))
    (hF : ∀ c ∈ F, Proper s m c o ∧ (support s m c).card = j ∧
      support s m c ⊆ A ∧ (∀ z, |c z| ≤ (H:ℤ)) ∧ (∀ x, b x = rowCorr s m c x)) :
    ∃ (R : Type) (_ : Finite R) (enc : F → R) (next : R → Finset (Z W s m)),
      (Nat.card R:ℝ) ≤
        exp ((j:ℝ)*(70*(log (Y*B)/B)+70000*((H:ℝ)*log (Y*B)/smallCut Y B))) ∧
      (∀ a : F, support s m a.val ⊆ next (enc a)) ∧
      (∀ r, ((next r).card:ℝ) ≤ j*exp (B^(2/3:ℝ))) := by
  let K := Y*B
  let D := smallCut Y B
  let r := radius K
  let L := 10*r+1
  let δ := (B^4)⁻¹
  let τ := (K^80)⁻¹
  let ε := (K^20)⁻¹
  let cap := (K^200)⁻¹
  let β := exp (-10*B)
  let J := A.image Prod.fst
  have hY₀ : 0 < Y := by linarith
  have hY₂ : 2 ≤ Y := by linarith
  have hLY : 2 ≤ log Y := (le_max_left _ _).trans hlog
  have hB₁ : 1 ≤ B := (one_le_pow₀ (by linarith : 1 ≤ log Y) (n := 16)).trans hB
  have hB₀ : 0 < B := by linarith
  have hKB : B ≤ K := by exact le_mul_of_one_le_left hB₀.le (by linarith)
  have hKY : Y ≤ K := le_mul_of_one_le_right hY₀.le hB₁
  have hK₂ : 2 ≤ K := hY₂.trans hKY
  have hK : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hr₀ : 0 ≤ r := mul_nonneg (by norm_num) (log_nonneg hK₁)
  have hL₀ : 0 ≤ L := by unfold L; positivity
  let : PseudoMetricSpace (X W m) := RoughLocalized.metric m L hL₀
  have hmetric (x y : X W m) : dist x y = posDist m L x y := rfl
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hH₀ : (0:ℝ) < H := by linarith
  have hH_Y : (H:ℝ) ≤ Y := by nlinarith only [hH₂,mul_le_mul_of_nonneg_right hH₁ hH₀.le]
  have hD : 0 < D := hY₀.trans_le (le_max_left _ _)
  have hD₂ : 2 ≤ D := hY₂.trans (le_max_left _ _)
  have hDK : D ≤ K := smallCut_le (by linarith) hB₁
  have hHD : (H:ℝ) ≤ D := hH_Y.trans (le_max_left _ _)
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hj₀ : (0:ℝ) < j := by positivity
  have ⟨_,hlogK,hlogKB⟩ := RoughCost.logarithms hY₀ hLY hB
  have hsn (p : P) : 0 < s p := by have := (hp (.inl p)).two_le; simp at this; omega
  have hmn (p : Q) : 0 < m p := by have := (hp (.inr p)).two_le; simp at this; omega
  have hm₂ (p : Q) : 2 ≤ m p := by
    have hh := hD₂.trans_lt (hmid p)
    have hh' : 2 < m p+1 := by exact_mod_cast hh
    omega
  have hmco : ∀ p q, p≠q → (m p+1).Coprime (m q+1) :=
    fun p q h => hco (.inr p) (.inr q) (Sum.inr_injective.ne h)
  have hhD (p : Q) : D/2 ≤ m p := by
    have hh := hmid p
    change D < ((m p+1:ℕ):ℝ) at hh
    push_cast at hh
    linarith
  have hfar (x y : X W m) (h : r < dist x y) :
      |RoughLocalized.entry m x y| ≤ cap := by
    rw [hmetric] at h
    dsimp only [cap]
    rw [← exp_far hK]
    exact (entry_far m L hm₂ x y).trans (exp_le_exp.mpr (by linarith))
  have hoff (x y : X W m) (h : x≠y) :
      |RoughLocalized.entry m x y| ≤ 2/D := by
    have hs := entry_off m hmn (show 0<D/2 by positivity) hhD h
    exact hs.trans_eq (by field_simp)
  have ball (i : ℕ) (hi : i ≤ 5) (x : X W m) :
      ((univ : Finset (X W m)).filter (fun y => dist x y ≤ (i:ℝ)*r)).card ≤ ⌊K^(800*i)⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hi' : (i:ℝ) ≤ 5 := by exact_mod_cast hi
    have hLi : (i:ℝ)*r < L := by dsimp [L]; nlinarith only [mul_le_mul_of_nonneg_right hi' hr₀,hr₀]
    rw [← exp_radius hK]
    simpa only [hmetric] using pos_ball m hmco x (show 0 ≤ (i:ℝ)*r by positivity) hLi
  have hJ : (J.card:ℝ) ≤ j*exp B := (by exact_mod_cast (card_image_le (s := A) (f := Prod.fst)) : _ ≤ _).trans hA
  have hCsmall : (Fintype.card (RoughEmbedding.J s):ℝ) ≤ 2*exp (C₀*rootSize B) := by
    have hR : 0 ≤ rootSize B := rpow_nonneg hB₀.le _
    have h4 : log 4 ≤ C₀ := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]
    have hh : Fintype.card (RoughEmbedding.J s) = Fintype.card (BasisDigits s)*2 := by
      simp [RoughEmbedding.J,Fintype.card_prod,Fintype.card_bool]
    rw [hh,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    have hh' : Fintype.card (BasisDigits s) ≤ Fintype.card (Digits s) := by
      apply Fintype.card_le_of_injective (short s)
      intro b d h
      funext p
      exact Fin.succ_injective _ (congrFun h p)
    exact mul_le_mul_of_nonneg_left
      ((by exact_mod_cast hh' : (Fintype.card (BasisDigits s):ℝ) ≤ _).trans
        (hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h4 hR)))) (by norm_num)

  obtain ⟨hΛ₁,hΛ₂,hΛ₃,hp₀,henergy,hεsmall,hnext⟩ :=
    RoughScales.scales (by linarith : 0 ≤ C₀) hY hlog hB hH₁ hH₂
  have hPr : (1+2*Fintype.card (RoughEmbedding.J s))*exp (-K) ≤ β := by
    change (1+4*exp (C₀*rootSize B))*exp (-K) ≤ β at hp₀
    exact (mul_le_mul_of_nonneg_right (by linarith only [hCsmall]) (exp_pos _).le).trans hp₀
  have hcol (y : X W m) : (∑ x ∈ J, RoughLocalized.entry m x y ^ 2) ≤ E₀*B^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    rwa [entry_col m hmn]
  let capS : ℕ := ⌊4*(j:ℝ)*log K/B^2⌋₊
  let capP : ℕ := ⌊4*(j:ℝ)*H/D⌋₊
  let capW : ℕ := ⌊16*(j:ℝ)*H/D⌋₊
  let Δ : ℕ := ⌊K^4000⌋₊
  let G₀ : ℕ := ⌊K^800⌋₊
  let G₁ : ℕ := ⌊K^1600⌋₊
  let First := RoughRecords.Packet A (Fin (2*H+1)) capS × RoughRecords.Packet J PUnit capS
  let pu (f : First) := publicSet s m J (RoughPackets.positions J f.2) o r δ τ ε
    (RoughPackets.positions A f.1) (RoughPackets.coeffValue A f.1) b
  let Good := {f : First // ((pu f).card:ℝ) ≤ j*K^1000}
  let Rest (f : Good) := RoughRecords.Packet J PUnit capS ×
    (RoughRecords.Packet (pu f.val) PUnit capP × {w : List (Option (Fin Δ)) // w.length ≤ capW})
  let Rec := Σ f : Good, Rest f
  let next (z : Rec) := reduced s m A (pu z.1.val) r Δ (RoughPackets.positions J z.2.1)
    (RoughPackets.positions (pu z.1.val) z.2.2.1) z.2.2.2.val
  have hshape (z : Rec) : ((next z).card:ℝ) ≤ j*exp (B^(2/3:ℝ)) := by
    have hGb (y : X W m) : (J.filter (fun x => dist y x ≤ 2*r)).card ≤ G₁ := by
      refine (Finset.card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_
      simpa only [Nat.cast_ofNat,show 800*2=1600 by decide] using ball 2 (by decide) y
    have hsize := reduced_card s m A (pu z.1.val) Δ G₁ (RoughPackets.positions J z.2.1)
      (RoughPackets.positions (pu z.1.val) z.2.2.1) z.2.2.2.val hGb
    have hw : (z.2.2.2.val.length:ℝ) ≤ 16*j := calc
      _ ≤ (capW:ℝ) := by exact_mod_cast z.2.2.2.property
      _ ≤ (16*(j:ℝ)*H)/D := Nat.floor_le (by positivity)
      _ ≤ _ := (div_le_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hHD (by positivity))
    have hSizeR : ((next z).card:ℝ) ≤ (((pu z.1.val).card:ℝ) +
        ((z.2.2.2.val.length:ℝ)+1)*(G₁:ℝ))*(Fintype.card (Digits s):ℝ) := by
      exact_mod_cast hsize
    have hh := next_size hK₂ hj₁ z.1.property hw (by positivity : 0 ≤ (G₁:ℝ))
      (Nat.floor_le (by positivity)) (by positivity : 0 ≤ (Fintype.card (Digits s):ℝ))
      hsmall hSizeR ?_ hB₀.le
    exact hh
    exact (mul_le_mul_of_nonneg_right hC₀ (add_nonneg (log_nonneg hK₁) (rpow_nonneg hB₀.le _))).trans hnext
  have exists_key (v : F) : ∃ z : Rec, support s m v.val ⊆ next z := by
    let c := v.val
    obtain ⟨hcPr,hcj,hcA,hcH,hcb⟩ := hF c v.property
    have hS : (support s m c).Nonempty := card_pos.mp (hcj.symm ▸ hj)
    have hJ₀ : J.Nonempty := (hS.image Prod.fst).mono (image_subset_image hcA)
    have hcR (z : Z W s m) : |(c z:ℝ)| ≤ H := by exact_mod_cast hcH z
    have hball (y : X W m) : (J.filter (fun x => dist y x ≤ r)).card ≤ G₀ := by
      refine (Finset.card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_
      simpa only [Nat.cast_one,one_mul,Nat.mul_one] using ball 1 (by decide) y
    obtain ⟨T,hT,bad,hbad,hTn,hbn,ho,hpub,hnear⟩ := exists_public s m c o J hJ₀ hS
      (image_subset_image hcA) b (fun x _ => hcb x) hsn (by positivity : 0<δ)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hB₁)) hH₀ (by positivity : 0<τ)
      (by positivity : 0<ε) (exp_pos _) (by positivity : 0<cap) hcR hfar hΛ₁ hΛ₂ hΛ₃ hPr hcol G₀ hball
    let U := publicSet s m J bad o r δ τ ε T c b
    have hbc : (bad.card:ℝ) ≤ 4*j := by
      have hh := (sparse_caps hB₁ hKB hlogK hj₀.le hJ).2.1
      have hh' : 4*β*J.card ≤ 4*j := by
        refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans ?_
        rw [show 4*β*((j:ℝ)*exp B) = (4*j)*exp (-9*B) by
          dsimp [β]; rw [show -9*B=-10*B+B by ring,exp_add]; ring]
        exact mul_le_of_le_one_right (by positivity) (by rw [← exp_zero]; apply exp_le_exp.mpr; linarith)
      exact hbn.trans hh'
    have hU : (U.card:ℝ) ≤ j*K^1000 := by
      rw [hcj] at hpub
      exact public_size hK₂ hKB hB₀.le hj₁ hbc hE₀ (hE.trans hKY)
        (Nat.floor_le (by positivity)) hpub
    have hTcap : T.card ≤ capS := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [hcj] at hTn
      exact hTn.trans (sparse_caps hB₁ hKB hlogK hj₀.le hJ).1
    have hbcap : bad.card ≤ capS :=
      (Nat.le_floor_iff (by positivity)).mpr (hbn.trans (sparse_caps hB₁ hKB hlogK hj₀.le hJ).2.1)
    let K₁ : First := (RoughPackets.coeffPacket A T (hT.trans hcA) hTcap H c hcH,
      RoughPackets.setPacket J bad hbad hbcap)
    have hK₁ : pu K₁ = U := by
      dsimp only [pu,K₁,U]
      simp only [RoughPackets.coeff_positions,RoughPackets.set_positions]
      exact publicSet_eq s m J bad o r δ τ ε T _ _ b
        (RoughPackets.coeff_read A T (hT.trans hcA) hTcap H c hcH)
    let k₁ : Good := ⟨K₁,hK₁.symm ▸ hU⟩
    obtain ⟨f,hf,g,hg,w,hfn,hgn,hwn,hcov⟩ := forest_recovery s m A c o U ho hcPr hsn hmn hp hco
      hcA hr₀ (by dsimp [L]; linarith) hmetric hH₀ hD (show 0 < K^3 by positivity)
      (show 0 ≤ 3*ε by positivity) hεsmall (show 0 ≤ cap by positivity) henergy hcR hnear hfar hoff Δ
      (fun x => by simpa only [Nat.cast_ofNat,show 800*5=4000 by decide] using ball 5 (by decide) x)
    rw [hcj] at hfn hgn hwn
    have hfn' : f.card ≤ capS := (Nat.le_floor_iff (by positivity)).mpr
      (hfn.trans (sparse_caps hB₁ hKB hlogK hj₀.le hJ).2.2)
    have hgn' : g.card ≤ capP := (Nat.le_floor_iff (by positivity)).mpr hgn
    have hwn' : w.length ≤ capW := (Nat.le_floor_iff (by positivity)).mpr hwn
    have hgp : g ⊆ pu k₁.val := hK₁.symm ▸ hg
    let K₂ : Rest k₁ :=
      (RoughPackets.setPacket J f hf hfn',
        RoughPackets.setPacket (pu k₁.val) g hgp hgn',⟨w,hwn'⟩)
    refine ⟨⟨k₁,K₂⟩,?_⟩
    dsimp only [next,K₂,k₁]
    simpa only [RoughPackets.set_positions,hK₁] using hcov
  have hCapS : (capS:ℝ) ≤ 4*(j:ℝ)*log K/B^2 := Nat.floor_le (by positivity)
  have hCapP : (capP:ℝ) ≤ 4*(j:ℝ)*H/D := Nat.floor_le (by positivity)
  have hCapW : (capW:ℝ) ≤ 16*(j:ℝ)*H/D := Nat.floor_le (by positivity)
  have hAlpha : (Fintype.card (Fin (2*H+1)):ℝ) ≤ K^3 := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
    have hh : (H:ℝ) ≤ K := hH_Y.trans hKY
    have hkk : (4:ℝ) ≤ K^2 := by simpa only [pow_two] using (show (4:ℝ) ≤ K*K by nlinarith only [hK₂,sq_nonneg (K-2)])
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hkk hK.le,hK₂]
  have hA' : (Fintype.card ↥A:ℝ) ≤ j*exp B := by simpa only [Fintype.card_coe] using hA
  have hJ' : (Fintype.card ↥J:ℝ) ≤ j*exp B := by simpa only [Fintype.card_coe] using hJ
  let u := (j:ℝ)*log K/B
  let v := (j:ℝ)*H*log K/D
  have h₁ : (Nat.card (RoughRecords.Packet A (Fin (2*H+1)) capS):ℝ) ≤ exp (37*u) := by
    refine (RoughCost.sparse_packet (n := j) (d := 3) (c := 4) hB₁ hK hlogK hlogKB (by norm_num)
      (by simp) hAlpha hA' hCapS).trans_eq ?_
    congr 1
    push_cast
    unfold u
    ring
  have h₂ : (Nat.card (RoughRecords.Packet J PUnit capS):ℝ) ≤ exp (13*u) := by
    refine (RoughCost.sparse_packet (n := j) (d := 0) (c := 4) hB₁ hK hlogK hlogKB (by norm_num)
      (by simp) (by simp) hJ' hCapS).trans_eq ?_
    congr 1
    push_cast
    unfold u
    ring
  have hFirst : (Nat.card Good:ℝ) ≤ exp (50*u) := by
    have h : Nat.card Good ≤ Nat.card First :=
      Nat.card_le_card_of_injective (fun x : Good => x.val) Subtype.val_injective
    refine (show (Nat.card Good:ℝ) ≤ Nat.card First by exact_mod_cast h).trans ?_
    exact (prod_cost h₁ h₂).trans_eq (by congr 1; ring)
  have hRest (z : Good) : (Nat.card (Rest z):ℝ) ≤ exp (13*u+68021*v) := by
    have hh : (Fintype.card ↥(pu z.val):ℝ) ≤ j*K^1000 := by
      simpa only [Fintype.card_coe] using z.property
    have h₃ : (Nat.card (RoughRecords.Packet (pu z.val) PUnit capP):ℝ) ≤ exp (4005*v) := by
      refine (RoughCost.public_packet (n := j) (e := 1000) (d := 0) (c := 4) hK hlogK hH₁ hD hDK
        (by norm_num) (by simp) (by simp) hh hCapP).trans_eq ?_
      congr 1
      push_cast
      unfold v
      ring
    have hw : (Fintype.card (Option (Fin Δ)):ℝ)+1 ≤ 2*K^4000 := by
      rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add]
      have hΔ := Nat.floor_le (show 0 ≤ K^4000 by positivity)
      have hK' : 2 ≤ K^4000 := hK₂.trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hK₁ (by decide : 1 ≤ 4000)))
      simp only [Nat.cast_one]
      linarith
    have h₄ : (Nat.card {w : List (Option (Fin Δ)) // w.length ≤ capW}:ℝ) ≤ exp (64016*v) := by
      refine (RoughCost.word (n := j) (d := 4000) (c := 16) hK hlogK hH₀.le hD (by norm_num)
        hw hCapW).trans_eq ?_
      congr 1
      push_cast
      unfold v
      ring
    exact (prod_cost h₂ (prod_cost h₃ h₄)).trans_eq (by congr 1; ring)
  have hCount : (Nat.card Rec:ℝ) ≤ exp ((j:ℝ)*(70*(log K/B)+70000*(H*log K/D))) := by
    refine (RoughCompose.sigma_bound_exp hFirst hRest).trans (exp_le_exp.mpr ?_)
    have hu : 0 ≤ u := by unfold u; positivity
    have hv : 0 ≤ v := by unfold v; positivity
    have hh : (j:ℝ)*(70*(log K/B)+70000*(H*log K/D))=70*u+70000*v := by
      unfold u v
      ring
    rw [hh]
    linarith
  choose key hkey using exists_key
  exact ⟨Rec,inferInstance,key,next,hCount,hkey,hshape⟩

end
end Unity.RoughMiddleCode
