import UniformCount.FiniteEntropy
import UniformCount.LocalPFRMeasure

/-! The finite sample formulation of the entropic PFR theorem, in bits. -/

open MeasureTheory ProbabilityTheory Function
open scoped Classical

namespace UniformCount
noncomputable section

variable {Ω G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Finite G]

namespace LocalPFR

/-- An observation on the product sample has the product law on its arguments. -/
theorem ent_prod_unif {Ω' α : Type} {s : Finset Ω} {t : Finset Ω'}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : Ω × Ω' → α)
    [MeasurableSpace ↥s] [MeasurableSingletonClass ↥s]
    [MeasurableSpace ↥t] [MeasurableSingletonClass ↥t]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ent (s ×ˢ t) f =
      H[fun w : ↥s × ↥t => f (w.1.val, w.2.val);
        (FairSum.unif ↥s).prod (FairSum.unif ↥t)] / Real.log 2 := by
  let _ : MeasurableSpace ↥(s ×ˢ t) := ⊤
  let _ : Nonempty ↥s := hs.to_subtype
  let _ : Nonempty ↥t := ht.to_subtype
  let e : (↥s × ↥t) ≃ ↥(s ×ˢ t) :=
    { toFun := fun p => ⟨(p.1, p.2), Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩⟩
      invFun := fun p => (⟨p.1.1, (Finset.mem_product.mp p.property).1⟩,
        ⟨p.1.2, (Finset.mem_product.mp p.property).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmap : (FairSum.unif (↥s × ↥t)).map e = FairSum.unif ↥(s ×ˢ t) := by
    rw [FairSum.unif, map_uniformOn (measurable_of_countable _) e.injective,
      Set.image_univ, e.surjective.range_eq]
  rw [ent_eq_entropy (hs.product ht), FairSum.unif_prod, ← hmap, entropy_def,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Ruzsa self distance, converted from natural units to bits. -/
theorem rdist_self {s : Finset Ω} (hs : s.Nonempty) (X : Ω → G)
    [MeasurableSpace ↥s] [MeasurableSingletonClass ↥s]
    [MeasurableSpace G] [MeasurableSingletonClass G] :
    d[fun w : ↥s => X w.val; FairSum.unif ↥s #
      fun w : ↥s => X w.val; FairSum.unif ↥s] / Real.log 2 =
      ent (s ×ˢ s) (fun w => X w.1 + X w.2) - ent s X := by
  let _ : Nonempty ↥s := hs.to_subtype
  let f : ↥s → G := fun w => X w.val
  have hf : Measurable f := measurable_of_countable _
  let μ := FairSum.unif ↥s
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hi : IndepFun (f ∘ Prod.fst) (f ∘ Prod.snd) (μ.prod μ) :=
    indepFun_fst_snd.comp hf hf
  have hsub : (f ∘ Prod.fst : ↥s × ↥s → G) - (f ∘ Prod.snd) =
      (fun p : ↥s × ↥s => X p.1.val + X p.2.val) := by
    funext p
    exact ZModModule.sub_eq_add _ _
  have h₁ := identDistrib_comp_fst hf μ μ
  have h₂ := identDistrib_comp_snd hf μ μ
  rw [ent_prod_unif hs hs, ent_eq_entropy hs X]
  change d[f; μ # f; μ] / Real.log 2 =
    H[fun p : ↥s × ↥s => X p.1.val + X p.2.val; μ.prod μ] / Real.log 2 -
      H[f; μ] / Real.log 2
  rw [← h₁.rdist_congr h₂, hi.rdist_eq (hf.comp measurable_fst) (hf.comp measurable_snd),
    h₁.entropy_congr, h₂.entropy_congr, hsub]
  ring

private theorem rescale (q b x c d : ℝ) (hp : 0 < c)
    (h₁ : 2 * q + b * c - x ≤ 10 * d) (h₂ : q ≤ 10 * d)
    (h₃ : |x - b * c| ≤ 10 * d) :
    (q / c + b - (x / c - q / c) ≤ 10 * (d / c)) ∧
      q / c ≤ 10 * (d / c) ∧ |x / c - b| ≤ 10 * (d / c) := by
  rw [← mul_div_assoc]
  refine ⟨?_, div_le_div_of_nonneg_right h₂ hp.le, ?_⟩
  · rw [show q / c + b - (x / c - q / c) = (2 * q + b * c - x) / c by
      field_simp
      ring]
    exact div_le_div_of_nonneg_right h₁ hp.le
  · rw [show x / c - b = (x - b * c) / c by field_simp, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right h₃ hp.le

end LocalPFR

/-- The same subspace satisfies the joint PFR bound and both marginal bounds. -/
theorem local_pfr_strong {s : Finset Ω} (hs : s.Nonempty) (X : Ω → G) :
    ∃ V : Submodule (ZMod 2) G,
      (ent s (fun w => V.mkQ (X w)) + (Module.finrank (ZMod 2) V : ℝ) -
         cond s X (fun w => V.mkQ (X w)) ≤
        10 * (ent (s ×ˢ s) (fun w => X w.1 + X w.2) - ent s X)) ∧
      ent s (fun w => V.mkQ (X w)) ≤
        10 * (ent (s ×ˢ s) (fun w => X w.1 + X w.2) - ent s X) ∧
      |ent s X - (Module.finrank (ZMod 2) V : ℝ)| ≤
        10 * (ent (s ×ˢ s) (fun w => X w.1 + X w.2) - ent s X) := by
  let _ : MeasurableSpace ↥s := ⊤
  let _ : MeasurableSpace G := ⊤
  let _ : Nonempty ↥s := hs.to_subtype
  let f : ↥s → G := fun w => X w.val
  let μ := FairSum.unif ↥s
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  obtain ⟨V, h₁, h₂, h₃⟩ :=
    LocalPFR.exists_subspace (μ := μ) (X := f) (measurable_of_countable _)
  have hx : ent s (fun w => (X w, V.mkQ (X w))) = ent s X :=
    ent_comp_eq_of_injective s X (fun x => (x, V.mkQ x))
      (fun _ _ he => congrArg Prod.fst he)
  refine ⟨V, ?_⟩
  rw [cond, hx, ← LocalPFR.rdist_self hs X,
    ent_eq_entropy hs (fun w => V.mkQ (X w)), ent_eq_entropy hs X]
  exact LocalPFR.rescale _ _ _ _ _ (Real.log_pos (by norm_num)) h₁ h₂ h₃

/-- The coset and conditional entropy bound from the single-node argument. -/
theorem local_pfr {s : Finset Ω} (hs : s.Nonempty) (X : Ω → G) :
    ∃ V : Submodule (ZMod 2) G,
      ent s (fun w => V.mkQ (X w)) + (Module.finrank (ZMod 2) V : ℝ) -
        cond s X (fun w => V.mkQ (X w)) ≤
        10 * (ent (s ×ˢ s) (fun w => X w.1 + X w.2) - ent s X) := by
  obtain ⟨V, h, -⟩ := local_pfr_strong hs X
  exact ⟨V, h⟩

end
end UniformCount
