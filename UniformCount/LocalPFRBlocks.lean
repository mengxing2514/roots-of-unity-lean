import UniformCount.LocalPFRJoint
import UniformCount.LocalPFRRefine

/-! Entropy on a partition, and independence preserved under addition of copies. -/

open Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

variable {Ω ι α γ : Type} {s : Finset Ω} {P : Parts ι}

/-- Each block is independent of all the remaining blocks together. -/
def BlockIndependent (s : Finset Ω) (P : Parts ι) (x : Ω → ι → α) : Prop :=
  ∀ U ∈ P.parts, ∀ F H : (ι → α) → ℝ,
    (∀ u v, (∀ i ∈ U, u i = v i) → F u = F v) →
    (∀ u v, (∀ i ∉ U, u i = v i) → H u = H v) →
      mean s (fun w => F (x w) * H (x w)) =
        mean s (fun w => F (x w)) * mean s (fun w => H (x w))

theorem BlockIndependent.add_copies [Add α] {x : Ω → ι → α} (h : BlockIndependent s P x) :
    BlockIndependent (s ×ˢ s) P (fun w => x w.1 + x w.2) := by
  intro U hu F H hF hH
  let f := fun u : ι → α => mean s (fun w => F (u + x w))
  let g := fun u : ι → α => mean s (fun w => H (u + x w))
  have hf : ∀ u v, (∀ i ∈ U, u i = v i) → f u = f v := by
    intro u v he
    apply mean_congr
    intro w _
    exact hF _ _ fun i hi => congrArg (· + x w i) (he i hi)
  have hg : ∀ u v, (∀ i ∉ U, u i = v i) → g u = g v := by
    intro u v he
    apply mean_congr
    intro w _
    exact hH _ _ fun i hi => congrArg (· + x w i) (he i hi)
  rw [mean_product, mean_product, mean_product]
  refine Eq.trans ?_ (h U hu f g hf hg)
  apply mean_congr
  intro w _
  exact h U hu (fun u => F (x w + u)) (fun u => H (x w + u))
    (fun _ _ he => hF _ _ fun i hi => congrArg (x w i + ·) (he i hi))
    (fun _ _ he => hH _ _ fun i hi => congrArg (x w i + ·) (he i hi))

def restrict (x : Ω → ι → α) (U : Finset ι) (w : Ω) (i : ↥U) : α := x w i.val

theorem eq_of_restrict (P : Parts ι) {x : Ω → ι → α} {u v : Ω}
    (h : ∀ U ∈ P.parts, restrict x U u = restrict x U v) : x u = x v := by
  funext i
  exact congrFun (h (P.piece i) (P.piece_mem i)) ⟨i, P.mem_piece i⟩

theorem BlockIndependent.ent_eq_sum {x : Ω → ι → α} (h : BlockIndependent s P x) :
    ent s x = ∑ U ∈ P.parts, ent s (restrict x U) := by
  let f := fun (U : Finset ι) (z : ι → α) (i : ↥U) => z i.val
  have he : ent s x = ent s (collect (restrict x) P.parts) := by
    apply ent_eq_of_iff
    intro u _ v _
    rw [collect_eq_iff]
    exact ⟨fun huv U _ => congrArg (f U) huv, eq_of_restrict P⟩
  rw [he]
  apply ent_collect_eq_sum
  intro U hU t ht hUt F H
  refine h U hU (fun z => F (f U z)) (fun z => H (collect f t z)) ?_ ?_
  · intro u v heq
    exact congrArg F (funext fun i => heq i.val i.property)
  · intro u v heq
    apply congrArg H
    apply (collect_eq_iff f t u v).mpr
    intro V hV
    funext i
    apply heq i.val
    intro hi
    have huv : U = V := (P.piece_eq_of_mem hU hi).symm.trans
      (P.piece_eq_of_mem (ht hV) i.property)
    exact hUt (huv.symm ▸ hV)

theorem ent_pair_le_sum (s : Finset Ω) (P : Parts ι) (x : Ω → ι → α) (y : Ω → ι → γ) :
    ent s (fun w => (x w, y w)) ≤
      ∑ U ∈ P.parts, ent s (fun w => (restrict x U w, restrict y U w)) := by
  let f := fun (U : Finset ι) (w : Ω) => (restrict x U w, restrict y U w)
  refine ent_le_sum_of_factors f P.parts ?_
  intro u _ v _ h
  exact Prod.ext (eq_of_restrict P fun U hu => congrArg Prod.fst (h U hu))
    (eq_of_restrict P fun U hu => congrArg Prod.snd (h U hu))

/-- The global residual is encoded by the separate residuals of the old blocks. -/
theorem ent_refine_le_sum (s : Finset Ω) (P : Parts ι)
    (Q : ∀ U : Finset ι, Parts ↥U) (x : Ω → ι → ZMod 2) :
    ent s (fun w => (P.refine Q).res (x w)) ≤
      ∑ U ∈ P.parts, ent s (fun w => (Q U).res (restrict x U w)) := by
  let f := fun U w => (Q U).res (restrict x U w)
  refine ent_le_sum_of_factors f P.parts ?_
  intro u _ v _ h
  apply ((P.refine Q).res_eq_iff _ _).mpr
  intro i j hij
  have hp := P.piece_eq_of_refine Q hij
  let U := P.piece i
  have hU : U ∈ P.parts := P.piece_mem i
  let a : ↥U := ⟨i, P.mem_piece i⟩
  let b : ↥U := ⟨j, (P.mem_piece_iff j i).mpr hp.symm⟩
  have hab : (Q U).piece a = (Q U).piece b := by
    apply Parts.liftBlock_injective U
    rw [← P.piece_refine Q hU a, ← P.piece_refine Q hU b]
    exact hij
  exact ((Q U).res_eq_iff _ _).mp (h U hU) a b hab

end
end UniformCount.LocalPFR
