module

public import UnityRelations.RoughCompression
public import UnityRelations.RoughStageTransport
public import UnityRelations.RoughProjectionTransport
public import UnityRelations.RoughClosing

@[expose] public section
namespace Unity.RoughStage

open Finset Real Filter CyclotomicBox BoundaryTransport RoughAxes RoughProperBase
open QL QL.Euclid QL.ReverseMinkowski
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

section Primes
variable {R : Finset ℕ} {A Q : ℝ}

private def label : (P (reference R A Q) ⊕ (P (low R A Q) ⊕ P (high R A Q))) → ℕ
  | .inl p => p.val
  | .inr (.inl p) => p.val
  | .inr (.inr p) => p.val

private theorem label_mem (p : P (reference R A Q) ⊕ (P (low R A Q) ⊕ P (high R A Q))) :
    label p ∈ R := by
  rcases p with p|(p|p)
  · exact (reference_mem p.property).1
  · exact (low_mem p.property).1
  · exact (high_mem p.property).1

private theorem label_inj : Function.Injective (label (R := R) (A := A) (Q := Q)) := by
  have nonRef (p : P (low R A Q)) : ¬(A < (p.val:ℝ) ∧ (p.val:ℝ) ≤ Q) :=
    (mem_filter.mp (mem_filter.mp p.property).1).2
  have leQ (p : P (low R A Q)) : (p.val:ℝ) ≤ Q := le_of_not_gt (mem_filter.mp p.property).2
  intro p q h
  rcases p with p|(p|p) <;> rcases q with q|(q|q)
  · exact congrArg Sum.inl (Subtype.ext h)
  · exfalso; exact nonRef q (by have hh := (reference_mem p.property).2; change p.val=q.val at h; rwa [← h])
  · exfalso; have hh := (reference_mem p.property).2.2
    have hq := (high_mem q.property).2
    change p.val=q.val at h
    rw [h] at hh
    exact hq.not_ge hh
  · exfalso; exact nonRef p (by have hh := (reference_mem q.property).2; change p.val=q.val at h; rwa [h])
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
  · exfalso; have hh := leQ p; have hq := (high_mem q.property).2
    change p.val=q.val at h
    rw [h] at hh
    exact hq.not_ge hh
  · exfalso; have hh := (high_mem p.property).2; have hq := (reference_mem q.property).2.2
    change p.val=q.val at h
    rw [h] at hh
    exact hh.not_ge hq
  · exfalso; have hh := (high_mem p.property).2; have hq := leQ q
    change p.val=q.val at h
    rw [h] at hh
    exact hh.not_ge hq
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)

private theorem label_eq (hp : ∀ p∈R, p.Prime)
    (p : P (reference R A Q) ⊕ (P (low R A Q) ⊕ P (high R A Q))) :
    Sum.elim (n (reference R A Q)) (Sum.elim (n (low R A Q)) (n (high R A Q))) p+1 = label p := by
  have h := hp _ (label_mem p)
  rcases p with p|(p|p) <;> exact Nat.sub_add_cancel h.one_lt.le

end Primes

theorem exists_stages : ∃ C : ℝ, 1 ≤ C ∧ RoughClosing.Stages C := by
  obtain ⟨Cref,hCref,hReference⟩ := RoughStageTransport.reference_bound
  obtain ⟨CE,hCE,hMiddle⟩ := RoughStageTransport.middle_bound
  obtain ⟨d,hd,hMixed⟩ := RoughRowBudget.absolute_mixed
  obtain ⟨K₀,hK₀,hGaussian⟩ := RoughRowBudget.gaussian_budget hd RoughRowCounting.rankGaussian_nonneg
  let C₀ := max 2000 (max CE K₀)
  let C := max 70000 (71+18*Cref+π+rankGaussianConstant)
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 70000).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [RoughScales.eventual_cutoff C₀] with H hCut
  intro R j K hR hjY hK x hx F hF
  classical
  obtain ⟨hF,Cenv,hCenv,hCover⟩ := hF
  by_cases hf : F.Nonempty
  · let Y : ℝ := PrimeDivisor.cutoff H
    let B := exp x
    let Z := Y*B
    let α := exp (B^2)
    let β := α*Z^10
    let D := RoughStageSize.smallCut Y B
    let l := n (low R α β)
    let k := n (reference R α β)
    let n₁ := n (high R α β)
    let s := Small R D α β
    let m := Mid R D α β
    let g := grid R D α β
    let e := RoughProjectionTransport.rowGridEquiv R D α β
    let o : RoughMiddleData.X (Row R α β) m := ((0,0),0)
    let cv : (Digits (n R) → ℤ) ↪ RoughMiddleData.C (Row R α β) s m :=
      ⟨fun c => c ∘ g,fun c d hc => funext fun a => by
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun hc (g.symm a)⟩
    let uncv : RoughMiddleData.C (Row R α β) s m ↪ (Digits (n R) → ℤ) :=
      ⟨fun c => c ∘ g.symm,fun c d hc => funext fun a => by
        simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun hc (g a)⟩
    have inv (c : Digits (n R) → ℤ) : uncv (cv c)=c := by
      funext a
      change c (g (g.symm a)) = c a
      rw [g.apply_symm_apply]
    have inv' (c : RoughMiddleData.C (Row R α β) s m) : cv (uncv c)=c := by
      funext a
      change c (g.symm (g a)) = c a
      rw [g.symm_apply_apply]
    let G₀ := F.map cv
    let Env := envelope R D α β Cenv
    have hY₀ : 0 < Y := by have := hCut.1; have : 2000 ≤ C₀ := le_max_left _ _; linarith
    have hLY : 2 ≤ log Y := (le_max_left _ _).trans hCut.2.1
    have hB : (log Y)^16 ≤ B := RoughScales.B_of_stage (by linarith) hx
    have hB₁ : 1 ≤ B := (one_le_pow₀ (by linarith : 1 ≤ log Y) (n := 16)).trans hB
    have hB₀ : 0 < B := exp_pos _
    have ⟨hZ,hlogZ,_⟩ := RoughCost.logarithms hY₀ hLY hB
    have hZ₁ : 1 ≤ Z := by
      change 1 ≤ Y*B
      rw [← exp_zero,← exp_log hZ]
      exact exp_le_exp.mpr (by linarith)
    have hCE' : CE ≤ Y := by
      have h := (le_max_left CE K₀).trans (le_max_right (2000:ℝ) _)
      linarith only [hCut.1,h]
    have hK₀' : K₀ ≤ Z := by
      have h := (le_max_right CE K₀).trans (le_max_right (2000:ℝ) _)
      exact (show K₀ ≤ Y by linarith only [hCut.1,h]).trans
        (le_mul_of_one_le_right hY₀.le hB₁)
    have hj₀ : 0 < j := by
      have hjY' : Y ≤ (j:ℝ) := by
        change (PrimeDivisor.cutoff H:ℝ) ≤ j
        exact_mod_cast hjY
      have h := hY₀.trans_le hjY'
      exact_mod_cast h
    have hKpos : 1 ≤ K := by
      obtain ⟨v,hv⟩ := hf
      have hz := (hF v hv).2.1
      have hh := (hF v hv).2.2.2 0
      have hp : 0 < |v 0| := abs_pos.mpr hz
      omega
    have hprime : ∀ p ∈ R, p.Prime := fun p hp => (hR p hp).1
    have hrough : ∀ p∈R, p.Prime ∧ Y < (p:ℝ) := fun p hp =>
      ⟨hprime p hp,by
        change (PrimeDivisor.cutoff H:ℝ) < p
        exact_mod_cast (hR p hp).2.1⟩
    have hp₃ (p : P (reference R α β) ⊕ (P (low R α β) ⊕ P (high R α β))) :
        (Sum.elim k (Sum.elim l n₁) p + 1).Prime := by
      rw [label_eq hprime]
      exact hprime _ (label_mem p)
    have hc₃ (p q : P (reference R α β) ⊕ (P (low R α β) ⊕ P (high R α β))) (h : p≠q) :
        (Sum.elim k (Sum.elim l n₁) p + 1).Coprime (Sum.elim k (Sum.elim l n₁) q + 1) := by
      rw [label_eq hprime,label_eq hprime]
      exact (Nat.coprime_primes (hprime _ (label_mem p)) (hprime _ (label_mem q))).mpr (label_inj.ne h)
    have hp₄ : ∀ p, (Sum.elim s m p+1).Prime :=
      fun p => split_primes D α β hprime (.inr (.inr p))
    have hc₄ : ∀ p q, p≠q → (Sum.elim s m p+1).Coprime (Sum.elim s m q+1) :=
      fun p q h => split_coprime D α β hprime (.inr (.inr p)) (.inr (.inr q))
        (Sum.inr_injective.ne (Sum.inr_injective.ne h))
    have hm (p : P (middle R D α β)) : D < (m p+1:ℕ) := by
      have h := middle_mem p.property
      rw [show m p+1=p.val from Nat.sub_add_cancel (hprime _ h.1).one_lt.le]
      exact h.2.1
    have hGram : (∏ p, (1+((m p:ℕ):ℝ)⁻¹)) ≤ CE*B^2 := by
      have h := hMiddle R D B β hB₁ hprime (0 : Digits m)
      rw [CyclotomicGram.sum_sq m (fun p => by
          have h : 2 ≤ m p+1 := (hp₄ (.inr p)).two_le
          omega)] at h
      exact h
    have hSmall : (Fintype.card (Digits s):ℝ) ≤ exp (log 4*RoughStageSize.rootSize B) := by
      rw [← CyclotomicRank.order_eq_card s]
      exact RoughStageTransport.small_order_bound hY₀.le hB₀.le hrough
    have hRef := hReference R B Z hB₁ hZ hlogZ hprime
    have hα : 2 ≤ α := by dsimp [α]; nlinarith only [add_one_le_exp (B^2),one_le_pow₀ hB₁ (n:=2)]
    have hdet := hMixed α Z hα hZ₁ (high R α β) (low R α β)
      (fun p hp => ⟨hprime _ (high_mem hp).1,(high_mem hp).2⟩)
      (fun p hp => ⟨hprime _ (low_mem hp).1,(low_mem hp).2⟩)
    have hcfg : ∀ c ∈ G₀, RoughMiddleData.Proper s m c o ∧
        (RoughMiddleData.support s m c).card=j ∧ RoughMiddleData.support s m c⊆Env ∧
        ∀ u, |c u| ≤ (K:ℤ) := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hc
      have hh := hF v hv
      refine ⟨RoughStageTransport.proper_for_localized R D α β v hh.1 hh.2.1,?_,?_,fun u => hh.2.2.2 (g u)⟩
      · exact (RoughStageTransport.support_grid_card R D α β v).trans hh.2.2.1
      · intro u hu
        exact (mem_envelope R D α β Cenv u).mpr
          (hCover v hv _ (mem_filter.mp hu).2)
    have hTot (c : RoughMiddleData.C (Row R α β) s m) (hc : c∈G₀) :
        RoughRowCounting.total n₁ l k (c ∘ e) = 0 := by
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hc
      have h := RoughProjectionTransport.lowGrid_total R D α β v
      rw [(hF v hv).1.1,Fintype.sum_prod_type] at h
      simp only [Fintype.sum_prod_type] at h
      rw [RoughRowCounting.total]
      convert h.symm using 1
      refine sum_congr rfl (fun z _ => sum_congr rfl (fun hi _ => sum_congr rfl (fun lo _ => ?_)))
      change (v (g (e (z,hi,lo))):ℂ)*(_*(_*_)) =
        (v (RoughProjectionTransport.lowGrid R D α β (z,hi,lo)):ℂ)*(_*(_*_))
      rw [RoughProjectionTransport.grid_rowGridEquiv,mul_comm (PrimeCycle.value l lo)]
    have hReadEq (c d : RoughMiddleData.C (Row R α β) s m)
        (hh : RoughRowCounting.read n₁ l k (c ∘ e) = RoughRowCounting.read n₁ l k (d ∘ e))
        (u : RoughMiddleData.X (Row R α β) m) : RoughMiddleData.rowCorr s m c u = RoughMiddleData.rowCorr s m d u := by
      have hr (f : RoughMiddleData.C (Row R α β) s m) :
          f ∘ e = uncv f ∘ RoughProjectionTransport.lowGrid R D α β := by
        funext z
        change f (e z) = f (g.symm (RoughProjectionTransport.lowGrid R D α β z))
        rw [← RoughProjectionTransport.grid_rowGridEquiv R D α β z,g.symm_apply_apply]
      rw [hr c,hr d] at hh
      have hh' := RoughProjectionTransport.read_eq_rowCorr R D α β (uncv c) (uncv d)
        (fun p => by
          change 0 < s p
          have h : 2 ≤ s p+1 := (hp₄ (.inl p)).two_le
          omega)
        (fun p => by
          change 0 < m p
          have h : 2 ≤ m p+1 := (hp₄ (.inr p)).two_le
          omega) hh u.1 u.2
      change RoughMiddleData.rowCorr s m (cv (uncv c)) u = _ at hh'
      rw [inv' c] at hh'
      exact hh'.trans (congrArg (fun b => RoughMiddleData.rowCorr s m b u) (inv' d))
    obtain ⟨G,hG,Code,hCode,enc,next,hHalf,hcnt,hinc,hsize⟩ := RoughCompression.encoding s m n₁ l k
      e Env G₀ o j K hj₀ hKpos (le_max_left _ _) hCut.1 hCut.2.1 hB
      (hCut.2.2 _ (by positivity) hK)
      (by simpa [Env,B] using hCenv) hCE.le hCE' hp₄ hc₄ hp₃ hc₃ hm hGram hSmall
      hcfg hTot hReadEq hCref hRef hd hK₀' hGaussian hdet
    let : Fintype Code := Fintype.ofFinite Code
    let I := G.attach.image enc
    let newEnv (a : Code) := (next a).map g.toEmbedding
    let child (a : Code) := F.filter (fun c => ∀ z, c z ≠0 → z ∈ newEnv a)
    let G' := G.map uncv
    have hHalf' : F.card ≤ 2*G'.card := by
      rw [show G₀.card=F.card from card_map _] at hHalf
      simpa [G'] using hHalf
    have coverChild (c : G) : uncv c.val ∈ child (enc c) := by
      have hh := hG c.property
      obtain ⟨v,hv,he⟩ := mem_map.mp hh
      refine mem_filter.mpr ⟨by rw [← he,inv]; exact hv,?_⟩
      intro z hz
      refine mem_map.mpr ⟨g.symm z,?_ ,g.apply_symm_apply z⟩
      apply hinc c
      exact mem_filter.mpr ⟨mem_univ _,hz⟩
    have hcF := RoughChain.card_le_twice_sum_of_cover I child F G' hHalf' (by
      intro c hc
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hc
      exact ⟨enc ⟨z,hz⟩,mem_image_of_mem _ (mem_attach G _),coverChild ⟨z,hz⟩⟩)
    have hcA (a : Code) : RoughClosing.Admissible R j K ((2/3:ℝ)*x) (child a) := by
      refine ⟨fun c hc => hF c (mem_filter.mp hc).1,newEnv a,?_,fun c hc => (mem_filter.mp hc).2⟩
      change (((next a).map g.toEmbedding).card:ℝ) ≤ j*exp (exp ((2/3:ℝ)*x))
      rw [card_map,← RoughScales.next_B]
      exact hsize a
    have hcount : (I.card:ℝ) ≤ exp (RoughChain.perStage j C K (log Y) x) := by
      refine (show (I.card:ℝ) ≤ Nat.card Code from by
        rw [Nat.card_eq_fintype_card]; exact_mod_cast card_le_univ I).trans (hcnt.trans (exp_le_exp.mpr ?_))
      obtain ⟨h₁,h₂⟩ := RoughBudget.stage_identities hY₀ hB₀
      rw [show log B = x from log_exp x] at h₁ h₂
      unfold RoughChain.perStage
      rw [h₁,h₂]
      change (j:ℝ)*((71+18*Cref+π+rankGaussianConstant)*log Z/B+70000*(K*log Z/D)) ≤
        (j:ℝ)*C*(log Z/B+K*(log Z/D)+log (2*(j:ℝ))/(j:ℝ))
      have hlog0 : 0 ≤ log Z := by linarith
      have ha : 0 ≤ log Z/B := by positivity
      have hb : 0 ≤ (K:ℝ)*log Z/D := by
        have : 0 < D := hY₀.trans_le (le_max_left _ _)
        positivity
      have hlogj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1≤j by omega)
      have hc : 0 ≤ log (2*(j:ℝ))/(j:ℝ) := div_nonneg (log_nonneg (by linarith)) (by positivity)
      let c₀ : ℝ := 71+18*Cref+π+rankGaussianConstant
      have h₁ : c₀ ≤ C := le_max_right _ _
      have h₂ : (70000:ℝ) ≤ C := le_max_left _ _
      have hjr : (0:ℝ) ≤ j := by positivity
      change (j:ℝ)*(c₀*log Z/B+70000*(K*log Z/D)) ≤ _
      calc
        _ = (j:ℝ)*(c₀*(log Z/B)+70000*(K*log Z/D)) := by ring
        _ ≤ (j:ℝ)*(C*(log Z/B)+C*(K*log Z/D)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₁ ha)
            (mul_le_mul_of_nonneg_right h₂ hb)) hjr
        _ ≤ (j:ℝ)*(C*(log Z/B)+C*(K*log Z/D)+C*(log (2*(j:ℝ))/(j:ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) hc)) hjr
        _ = _ := by ring
    let ix : I ≃ Fin I.card := (Fintype.equivFin I).trans
      (finCongr (Fintype.card_coe I))
    have hs := Equiv.sum_comp ix.symm (fun a : I => ((child a.val).card:ℝ))
    refine ⟨I.card,fun j => child (ix.symm j).val,?_,fun j => hcA (ix.symm j).val,hcount⟩
    rw [hs,Finset.sum_coe_sort I (fun a => ((child a).card:ℝ))]
    exact hcF

  · have he := not_nonempty_iff_eq_empty.mp hf
    refine ⟨0,Fin.elim0,?_,fun i => i.elim0,?_⟩
    · simp [he]
    · rw [Nat.cast_zero]
      exact (exp_pos _).le

/-- The finite colouring and both optimal asymptotic bounds for rational
relations of every coefficient height. -/
theorem theorem13 : Colouring13.Target := by
  obtain ⟨C,hC,hs⟩ := exists_stages
  exact RoughClosing.theorem13_of_stages hC hs

end
end Unity.RoughStage
