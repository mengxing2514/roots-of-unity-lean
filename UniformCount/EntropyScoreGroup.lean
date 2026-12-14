import UniformCount.EntropyScoreBase

/-!
The Kaimanovich–Vershik inequality in PFR applies to a countable group.
For each comparison, all relevant outcomes and both new elements lie in
one finitely generated additive subgroup of ℂ.
-/

open MeasureTheory ProbabilityTheory Function

namespace UniformCount.FairSum
noncomputable section

section Lift

variable {G Ω : Type} [AddCommGroup G] [MeasurableSpace G]
  [Countable G] [MeasurableSingletonClass G]
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [Nonempty Ω] in
theorem Represents.lift_entropy {A : Multiset ℂ} {e : G →+ ℂ} {f : Ω → G}
    (h : Represents A (e ∘ f)) (he : Injective e) :
    nats A = H[f; unif Ω] := by
  rw [h.entropy, entropy_comp_of_injective _ (measurable_of_countable f) e he]

omit [Countable G] [MeasurableSingletonClass G] in
private theorem extend_ident {T : Type} [MeasurableSpace T] {μ : Measure T}
    [IsProbabilityMeasure μ] [MeasurableAdd₂ G] {v : G} {f : Ω → G} {X Y : T → G}
    (hX : IdentDistrib X (coin v) μ (unif Bool))
    (hY : IdentDistrib Y f μ (unif Ω)) (hind : IndepFun X Y μ) :
    IdentDistrib (X + Y) (extend v f) μ (unif (Bool × Ω)) := by
  rw [← unif_prod]
  have hx : Measurable (coin v) := measurable_of_countable _
  have hy : Measurable f := measurable_of_countable _
  exact (hX.trans (measurePreserving_fst.identDistrib hx.aemeasurable)).add
    (hY.trans (measurePreserving_snd.identDistrib hy.aemeasurable)) hind (indepFun_prod hx hy)

/-- On a countable group, adding one fair bit has a nonnegative gain,
at most `log 2`. The gain decreases upon adding another independent bit. -/
private theorem group_bounds {A : Multiset ℂ} (e : G →+ ℂ) (he : Injective e)
    (v w : G) (f : Ω → G) (hf : Represents A (e ∘ f)) :
    nats A ≤ nats (e v ::ₘ A) ∧
    nats (e v ::ₘ A) - nats A ≤ Real.log 2 ∧
    nats (e v ::ₘ e w ::ₘ A) - nats (e w ::ₘ A) ≤ nats (e v ::ₘ A) - nats A := by
  let _ : MeasurableAdd₂ G := ⟨measurable_of_countable _⟩
  have : FiniteRange (coin w) := ⟨Set.finite_range _⟩
  have : FiniteRange (coin v) := ⟨Set.finite_range _⟩
  have : FiniteRange f := ⟨Set.finite_range _⟩
  obtain ⟨T, mT, μ, X, Y, Z, hμ, hi, hX, hY, hZ, dx, dy, dz, fx, fy, fz⟩ :=
    independent_copies3_nondep_finiteRange (measurable_of_countable (coin w))
      (measurable_of_countable f) (measurable_of_countable (coin v))
      (unif Bool) (unif Ω) (unif Bool)
  have hm : ∀ i : Fin 3, Measurable (![X, Y, Z] i) :=
    Fin.cases hX (Fin.cases hY (Fin.cases hZ Fin.rec0))
  have hxy : IndepFun X Y μ := hi.indepFun (i := 0) (j := 1) (by decide)
  have hzy : IndepFun Z Y μ := hi.indepFun (i := 2) (j := 1) (by decide)
  have hzxy : IndepFun Z (X + Y) μ :=
    hi.indepFun_add_right hm 2 0 1 (by decide) (by decide)
  have dxy := extend_ident dx dy hxy
  have dzy := extend_ident dz dy hzy
  have dzxy := extend_ident dz dxy hzxy
  have hw := hf.extend e w
  rw [hf.lift_entropy he, (hf.extend e v).lift_entropy he, hw.lift_entropy he,
    (hw.extend e v).lift_entropy he, ← dy.entropy_congr, ← dzy.entropy_congr,
    ← dxy.entropy_congr, ← dzxy.entropy_congr]
  refine ⟨(le_max_right _ _).trans (max_entropy_le_entropy_add hZ hY hzy), ?_, ?_⟩
  · have hz : H[Z; μ] ≤ Real.log 2 := by
      rw [dz.entropy_congr]
      have hc := entropy_comp_le (unif Bool) measurable_id (coin v)
      have hu := entropy_le_log_card (id : Bool → Bool) (unif Bool)
      simpa using hc.trans hu
    have hs : H[Z + Y; μ] ≤ H[Z; μ] + H[Y; μ] := by
      exact (entropy_comp_le μ (hZ.prodMk hY) (fun p : G × G => p.1 + p.2)).trans
        (entropy_pair_le_add hZ hY μ)
    exact (sub_le_iff_le_add.mpr (hs.trans (add_le_add_left hz _)))
  · rw [add_comm Z (X + Y), add_comm Z Y]
    exact kaimanovich_vershik hi hX hY hZ

end Lift

/-- The countable group needed for a single inequality can depend on all
the finitely many outcomes involved. -/
theorem bounds (A : Multiset ℂ) (v w : ℂ) :
    nats A ≤ nats (v ::ₘ A) ∧ nats (v ::ₘ A) - nats A ≤ Real.log 2 ∧
    nats (v ::ₘ w ::ₘ A) - nats (w ::ₘ A) ≤ nats (v ::ₘ A) - nats A := by
  obtain ⟨Ω, inst, ne, f, hf⟩ := exists_represents A
  let _ : MeasurableSpace Ω := ⊤
  let S : Set ℂ := insert v (insert w (Set.range f))
  let G := Submodule.span ℤ S
  have hS : S.Finite := ((Set.finite_range f).insert w).insert v
  let _ : Module.Finite ℤ G := Module.Finite.of_fg (Submodule.fg_span hS)
  let _ : Countable G := Countable.of_moduleFinite (R := ℤ)
  let e : G →+ ℂ := G.subtype.toAddMonoidHom
  let v' : G := ⟨v, Submodule.subset_span (Set.mem_insert _ _)⟩
  let w' : G := ⟨w, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let f' : Ω → G := fun i => ⟨f i, Submodule.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))⟩
  exact group_bounds e (fun _ _ h => Subtype.ext h) v' w' f' hf

end
end UniformCount.FairSum
