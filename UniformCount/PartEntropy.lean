import UniformCount.PartEntropyBlocks
import UniformCount.FibreEntropyOn

/-! Entropy of the block sums in all nodes, conditioned on block differences. -/

namespace UniformCount
noncomputable section
open scoped Classical

variable {Ω ι C A : Type}

/-- An observation recovered from a family of messages costs no more than
their individual entropies added together.  Alphabets may depend on the node. -/
theorem ent_le_family [Fintype C] {D : C → Type} (s : Finset Ω) (x : Ω → A)
    (d : ∀ c, Ω → D c)
    (hx : ∀ w ∈ s, ∀ z ∈ s, (∀ c, d c w = d c z) → x w = x z) :
    ent s x ≤ ∑ c : C, ent s (d c) := by
  let obs (k : Finset C) (w : Ω) : ∀ i : k, D i := fun i => d i w
  have hh (k : Finset C) : ent s (obs k) ≤ ∑ c ∈ k, ent s (d c) := by
    induction k using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact le_of_eq (ent_eq_zero_of_constant fun w _ z _ => by
        funext i
        exact False.elim (Finset.notMem_empty _ i.property))
    | @insert i k hi ih =>
      rw [Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add le_rfl ih)
      refine le_trans ?_ (ent_pair_le_add s (d i) (obs k))
      apply ent_le_of_factors
      intro w _ z _ h
      funext j
      rcases j with ⟨j, hj⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩
  apply le_trans _ (hh Finset.univ)
  apply ent_le_of_factors
  exact fun w hw z hz h => hx w hw z hz fun c => congrFun h ⟨c, Finset.mem_univ c⟩

theorem BitScore.change_values_le [DecidableEq ι] (F : BitScore) (k b : Finset ι) (f g : ι → ℂ)
    (he : ∀ i ∈ k, i ∉ b → f i = g i) :
    F.H (bag k f) ≤ F.H (bag k g) + ∑ i ∈ k, if i ∈ b then (1 : ℝ) else 0 := by
  have hsub : k \ b ⊆ k := Finset.sdiff_subset
  have hsame : bag (k \ b) f = bag (k \ b) g := by
    refine Multiset.map_congr rfl fun i hi => ?_
    have h := Finset.mem_sdiff.mp (show i ∈ k \ b from hi)
    exact he i h.1 h.2
  have hle (v : ι → ℂ) : bag (k \ b) v ≤ bag k v :=
    Multiset.map_le_map (Finset.val_le_iff.mpr hsub)
  obtain ⟨B, hB⟩ := Multiset.le_iff_exists_add.mp (hle f)
  have hc := congrArg Multiset.card hB
  simp only [bag, Multiset.card_add, Multiset.card_map, Finset.card_val] at hc
  have hcard : B.card = (k ∩ b).card :=
    Nat.add_left_cancel (hc.symm.trans (Finset.card_sdiff_add_card_inter k b).symm)
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, ← hcard, hB, hsame]
  exact (F.add_le_card _ _).trans (add_le_add (F.mono (hle g)) le_rfl)

namespace Parts

variable (P : Parts ι)

/-- The entropy of the block values, added separately over the nodes. -/
def nodeEntropy [Fintype C] (u : ι → C) (v : ι → ℂ) : ℝ :=
  ∑ c : C, entropyScore.H (bag (P.inNode u c) (blockVal v))

def nodeBits (u : ι → C) (X : Ω → ι → ZMod 2) (c : C) (w : Ω) : P.inNode u c → Bool :=
  Fibre.observe (P.inNode u c) (fun z => repBit (X z)) w

theorem ent_le_nodeBits [Fintype C] (s : Finset Ω) (u : ι → C) (hfit : P.fits u)
    (X : Ω → ι → ZMod 2) (x : ι → ZMod 2) (hr : ∀ w ∈ s, P.res x = P.res (X w)) :
    ent s X ≤ ∑ c : C, ent s (P.nodeBits u X c) := by
  refine ent_le_family (D := fun c => P.inNode u c → Bool) s X (P.nodeBits u X) ?_
  intro w hw z hz h
  funext i
  have ht := P.piece_mem i
  have hi := P.mem_piece i
  apply P.eq_of_res_rep ((hr w hw).symm.trans (hr z hz)) ht hi
  exact congrFun (h (u i)) ⟨P.piece i, P.node_mem hfit ht hi⟩

variable [Fintype ι]

theorem one_node_bound (s : Finset Ω) (hs : s.Nonempty) (u : ι → C) (hfit : P.fits u)
    (X : Ω → ι → ZMod 2) (v : ι → ℂ) (x : ι → ZMod 2)
    (hr : ∀ w ∈ s, P.res x = P.res (X w)) (c : C)
    (hz : ∀ w ∈ s, ∑ i ∈ Finset.univ.filter (fun i => u i = c ∧ X w i = 1), v i = 0) :
    entropyScore.H (bag (P.inNode u c) (blockVal v)) ≤
      3 * (((P.inNode u c).card : ℝ) - ent s (P.nodeBits u X c)) +
      ∑ t ∈ P.inNode u c, if t ∈ P.cut x then (1 : ℝ) else 0 := by
  have hcost := entropyScore.change_values_le (P.inNode u c) (P.cut x)
    (blockVal v) (signedVal v x)
    (fun t ht hc => (P.signedVal_uncut v x (P.mem_inNode_iff.mp ht).1 hc).symm)
  refine hcost.trans (add_le_add ?_ le_rfl)
  refine fibre_entropy_bound_on s hs (P.inNode u c) (fun w => repBit (X w)) (signedVal v x) ?_
  intro w hw z hz'
  exact (P.signed_sum_zero hfit c v (hr w hw) (hz w hw)).trans
    (P.signed_sum_zero hfit c v (hr z hz') (hz z hz')).symm

variable [Fintype C]

theorem fixed_res_bound (s : Finset Ω) (hs : s.Nonempty) (u : ι → C) (hfit : P.fits u)
    (X : Ω → ι → ZMod 2) (v : ι → ℂ) (x : ι → ZMod 2)
    (hr : ∀ w ∈ s, P.res x = P.res (X w))
    (hz : ∀ w ∈ s, ∀ c : C, ∑ i ∈ Finset.univ.filter (fun i => u i = c ∧ X w i = 1), v i = 0) :
    P.nodeEntropy u v ≤ 3 * ((P.parts.card : ℝ) - ent s X) + (P.cut x).card := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    P.one_node_bound s hs u hfit X v x hr c (fun w hw => hz w hw c))
  have hc : ∑ c : C, ((P.inNode u c).card : ℝ) = (P.parts.card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      P.sum_inNode hfit (fun _ => (1 : ℝ))
  have hcut := P.sum_inNode hfit (fun t => if t ∈ P.cut x then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (P.cut_subset x)] at hcut
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hc, hcut] at hsum
  exact hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (P.ent_le_nodeBits s u hfit X x hr) _)
      (by norm_num)) le_rfl)

/-- The node form of (C) on the fibres of the relative colours.  The sum
over cut blocks is charged once, before averaging over the relative colours. -/
theorem node_entropy_bound (s : Finset Ω) (hs : s.Nonempty) (u : ι → C) (hfit : P.fits u)
    (X : Ω → ι → ZMod 2) (v : ι → ℂ)
    (hz : ∀ w ∈ s, ∀ c : C, ∑ i ∈ Finset.univ.filter (fun i => u i = c ∧ X w i = 1), v i = 0) :
    P.nodeEntropy u v ≤ 3 * ((P.parts.card : ℝ) - cond s X (fun w => P.res (X w))) +
      mean s (fun w => ((P.cut (X w)).card : ℝ)) := by
  let Q := fun w => P.res (X w)
  have hh := mean_mono (s := s) (f := fun _ => P.nodeEntropy u v)
    (g := fun w => 3 * ((P.parts.card : ℝ) - ent (cell s Q w) X) + (P.cut (X w)).card) (by
      intro w hw
      refine P.fixed_res_bound (cell s Q w) (cell_nonempty Q hw) u hfit X v (X w) ?_ ?_
      · exact fun z hz' => (mem_cell.mp hz').2.symm
      · exact fun z hz' => hz z (mem_cell.mp hz').1)
  rw [mean_const hs, mean_add, mean_const_mul, mean_sub, mean_const hs] at hh
  rw [cond_eq_mean]
  exact hh

end Parts
end
end UniformCount
