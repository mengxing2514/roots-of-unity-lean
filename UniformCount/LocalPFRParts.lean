import UniformCount.LocalPFRSample
import UniformCount.DoubleMinor
import UniformCount.DoubleMinorQuotient
import UniformCount.Parts

/-! Pass from a vector subspace to the partition by equal coordinate restrictions. -/

open Module Finset
open scoped Classical

namespace UniformCount.LocalPFR
noncomputable section

open DoubleMinor

local notation "𝔽" => ZMod 2

variable {Ω ι R : Type} [Fintype R] {s : Finset Ω} (row : Ω → ι → R)

/-- At any slot, adding a constant to the first row bits bijects the two fibres. -/
theorem ent_X_slot (hs : s.Nonempty) (i : ι) :
    ent (sample R s) (fun w => X row w i) = 1 := by
  let _ : DecidableEq 𝔽 := fun a b => Classical.propDecidable (a = b)
  let S := sample R s
  let F : Scene Ω R → 𝔽 := fun w => X row w i
  let e : 𝔽 → Scene Ω R → Scene Ω R :=
    fun c w => (w.1, (fun r => w.2.1 r + c), w.2.2)
  have hmap {a b u : Scene Ω R} (hu : u ∈ cell S F a) : e (F b - F a) u ∈ cell S F b := by
    obtain ⟨hu, he⟩ := mem_cell.mp hu
    refine mem_cell.mpr ⟨(mem_sample _).mpr ((mem_sample u).mp hu), ?_⟩
    change F u + (F b - F a) = F b
    rw [he]
    abel
  have hinv (a b : 𝔽) (w : Scene Ω R) : e (a - b) (e (b - a) w) = w := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext r
    change w.2.1 r + (b - a) + (a - b) = w.2.1 r
    abel
  obtain ⟨w, _⟩ := sample_nonempty R hs
  have hcard : ∀ v ∈ S, (cell S F v).card = (cell S F w).card := by
    intro v _
    exact Finset.card_bij' (fun u _ => e (F w - F v) u) (fun u _ => e (F v - F w) u)
      (fun _ h => hmap h) (fun _ h => hmap h) (fun _ _ => hinv _ _ _) (fun _ _ => hinv _ _ _)
  have himg : S.image F = univ := by
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨p, hp⟩ := hs
    exact Finset.mem_image.mpr ⟨(p, (fun _ => a), 0), (mem_sample _).mpr hp, rfl⟩
  change ent S F = 1
  rw [ent_eq_bitLog_image_of_const_card hcard, himg, Finset.card_univ, ZMod.card, bitLog,
    Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

variable [Fintype ι]

/-- Two slots are grouped exactly when all vectors of W agree on them. -/
def coordParts (W : Submodule 𝔽 (ι → 𝔽)) : Parts ι :=
  Parts.ofFun (fun i (v : W) => v.val i)

variable (W : Submodule 𝔽 (ι → 𝔽))

theorem card_coordParts : (coordParts W).parts.card = (coordinates W).card := by
  unfold coordParts coordinates
  rw [Parts.card_ofFun]
  have h (a b : DecidableEq (W → 𝔽)) :
      (@Finset.image ι (W → 𝔽) a (fun i v => v.val i) univ).card =
      (@Finset.image ι (W → 𝔽) b (fun i v => v.val i) univ).card := by
    rw [Subsingleton.elim a b]
  exact h _ _

omit [Fintype ι] in
theorem sub_mem_of_eq {a b : ι → 𝔽} (h : W.mkQ a = W.mkQ b) : a - b ∈ W := by
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ (a - b) = 0
  rw [map_sub, h, sub_self]

theorem res_of_eq {a b : ι → 𝔽} (h : W.mkQ a = W.mkQ b) :
    (coordParts W).res a = (coordParts W).res b := by
  refine ((coordParts W).res_eq_iff a b).mpr ?_
  intro i j hij
  have hc : (fun v : W => v.val i) = (fun v : W => v.val j) :=
    (Parts.piece_ofFun_iff (fun k (v : W) => v.val k) i j).mp hij
  have hd : a i - b i = a j - b j := congrFun hc ⟨a - b, sub_mem_of_eq W h⟩
  calc
    _ = (a i - b i) - (a j - b j) + (b i - b j) := by abel
    _ = _ := by rw [hd, sub_self, zero_add]

theorem ent_res_le (s : Finset Ω) (x : Ω → ι → 𝔽) :
    ent s (fun w => (coordParts W).res (x w)) ≤ ent s (fun w => W.mkQ (x w)) :=
  ent_le_of_factors fun _ _ _ _ he => res_of_eq W he

/-- A zero coordinate exposes a full fair bit in the quotient. -/
theorem one_le_ent_of_zero (hs : s.Nonempty) (h0 : 0 ∈ coordinates W) :
    1 ≤ ent (sample R s) (fun w => W.mkQ (X row w)) := by
  obtain ⟨i, hi⟩ := (mem_coordinates W 0).mp h0
  rw [← ent_X_slot row hs i]
  apply ent_le_of_factors
  intro u _ v _ he
  apply sub_eq_zero.mp
  exact congrFun hi ⟨X row u - X row v, sub_mem_of_eq W he⟩

theorem card_coordParts_le (hs : s.Nonempty) {b : ℕ}
    (h : ((coordinates W).erase 0).card ≤ b) :
    ((coordParts W).parts.card : ℝ) ≤ b + ent (sample R s) (fun w => W.mkQ (X row w)) := by
  rw [card_coordParts]
  by_cases h0 : 0 ∈ coordinates W
  · have hc : (coordinates W).card ≤ b + 1 := by
      rw [card_erase_of_mem h0] at h
      omega
    exact (show ((coordinates W).card : ℝ) ≤ b + 1 by exact_mod_cast hc).trans
      (add_le_add_right (one_le_ent_of_zero row W hs h0) _)
  · rw [erase_eq_of_notMem h0] at h
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (ent_nonneg _ _))

end
end UniformCount.LocalPFR
