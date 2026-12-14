import UniformCount.PartCompareConditional
import UniformCount.PartCompareDefs
import UniformCount.EntropyLevelsLocal

/-!
Apply the conditional comparison to successive observed prefixes.
The fresh row bit is independent of the bit used to extend the prefix.
-/

namespace UniformCount.Trial

open Finset
open scoped Classical

noncomputable section

variable {Ω Γ α β : Type} [Fintype Ω] [Fintype Γ]

private theorem cond_pull (e : Ω ≃ Γ) (x : Γ → α) (y : Γ → β) :
    cond univ (fun w => x (e w)) (fun w => y (e w)) = cond univ x y := by
  unfold cond
  rw [ent_univ_equiv e (fun v => (x v, y v)), ent_univ_equiv e y]

private theorem cond_skip [Nonempty Γ] (x : Ω × Γ → α) (y : Ω × Γ → β) :
    cond (univ : Finset ((Ω × Γ) × Γ)) (fun p => x (p.1.1, p.2))
      (fun p => y (p.1.1, p.2)) = cond univ x y := by
  let e : (Ω × Γ) × Γ ≃ (Ω × Γ) × Γ :=
    ⟨fun p => ((p.1.1,p.2),p.1.2), fun p => ((p.1.1,p.2),p.1.2), fun _ => rfl, fun _ => rfl⟩
  refine (cond_pull e (fun q => x q.1) (fun q => y q.1)).trans ?_
  unfold cond
  rw [ent_univ_fst (fun q => (x q, y q)), ent_univ_fst y]

private theorem mean_drop [Nonempty Γ] (f : Ω → ℝ) :
    mean (univ : Finset (Ω × Γ)) (fun p => f p.1) = mean univ f := by
  rw [← univ_product_univ]
  exact mean_prod_fst univ_nonempty f

variable {K S G : Type} [Fintype K] [Fintype S] [Fintype G] [Mul G]

/-- Compare the partitions before and after exposing one more row bit. -/
theorem compare_adjacent (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) :
    mean univ (fun p : World R K S G (Word j) × (R → Bit) =>
      (((partition a z p.1).parts \ (partition a z (worldSuccEquiv R K S G j p)).parts).card : ℝ)
      + ((partition a z (worldSuccEquiv R K S G j p)).parts \ (partition a z p.1).parts).card)
    ≤ 3 * (partitionCount R a z j + partitionCount R a z (j+1) -
      2 * (newEnt R (Word (j+1)) a z - partitionResEnt R a z j - partitionResEnt R a z (j+1))) := by
  let Draw := World R K S G (Word j) × (R → Bit)
  let Dbl := Draw × (R → Bit)
  let e := worldSuccEquiv R K S G j
  let f := Equiv.prodCongr e (Equiv.refl (R → Bit))
  let P (p : Dbl) := partition a z p.1.1
  let Q (p : Dbl) := partition a z (e p.1)
  let X (p : Dbl) := next a (f p)
  let U (p : Dbl) := obs a z p.1.1
  let Z (p : Dbl) := obs a z (e p.1)
  have joint : ∀ u ∈ (univ : Finset Dbl), ∀ v ∈ (univ : Finset Dbl),
      Z u = Z v → U u = U v := by
    intro u _ v _ h
    exact congrArg Prod.snd ((obs_succ_iff a z j u.1 v.1).mp h)
  have bound := Parts.compare_cond univ X P Q U Z Z
    (fun _ _ _ _ h => partition_congr a z h)
    (fun _ _ _ _ h => partition_congr a z h) joint (fun _ _ _ _ h => h)
  have hX : cond univ X Z = newEnt R (Word (j+1)) a z :=
    cond_pull f (next a) (fun w => obs a z w.1)
  have hP : cond univ (fun p => (P p).res (X p)) U = partitionResEnt R a z j :=
    cond_skip (fun w : Draw => (partition a z w.1).res (next a w)) (fun w => obs a z w.1)
  have hQ : cond univ (fun p => (Q p).res (X p)) Z = partitionResEnt R a z (j+1) :=
    cond_pull f (fun w => (partition a z w.1).res (next a w)) (fun w => obs a z w.1)
  have pcount : mean univ (fun p => ((P p).parts.card : ℝ)) = partitionCount R a z j :=
    (mean_drop (Γ := R → Bit) (fun w : Draw => ((partition a z w.1).parts.card : ℝ))).trans
      (mean_drop (Γ := R → Bit) (fun w => ((partition a z w).parts.card : ℝ)))
  have qcount : mean univ (fun p => ((Q p).parts.card : ℝ)) = partitionCount R a z (j+1) :=
    (mean_drop (Γ := R → Bit) (fun w : Draw => ((partition a z (e w)).parts.card : ℝ))).trans
      (mean_univ_equiv e (fun w => ((partition a z w).parts.card : ℝ)))
  rw [pcount, qcount, hX, hP, hQ] at bound
  have full := (mean_drop (Γ := R → Bit) (fun p : Draw =>
    Parts.mismatch (partition a z p.1) (partition a z (e p)))).symm.le.trans bound
  apply le_trans _ full
  apply mean_mono
  intro p _
  apply le_of_eq
  unfold Parts.mismatch
  congr 3 <;> ext t <;> simp only [mem_sdiff, e]

end
end UniformCount.Trial
