module

public import UnityRelations.VariableDefs
public import UnityRelations.GrowthOrdered
public import UnityRelations.RoughTreeBase
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting row lengths and restoring the order of a normalized tuple

Pad the unused length with a blank symbol. The resulting multiset of
fixed cardinality determines the length at every index. For tuples
the last coordinate is fixed at one, so only the other coordinates
are permuted. The real-valued fibre estimate is RoughTree.fibres.
-/

@[expose] public section

noncomputable section
namespace Unity.VariableCounting
open Finset Unity.Growth
open scoped Classical

/-- The number of length vectors on an arbitrary finite index type. -/
theorem lengths_of_card {ι : Type*} [Fintype ι] (N : ℕ) (F : Finset (ι → ℕ))
    (hb : Fintype.card ι ≤ N) (hf : ∀ u ∈ F, ∑ b, u b ≤ N) : F.card ≤ 4^N := by
  let code := fun u : F =>
    (∑ b, Multiset.replicate (u.val b) (some b)) +
      Multiset.replicate (N - ∑ b, u.val b) (none : Option ι)
  have hsize (u : F) : (code u).card = N := by
    simp only [code,Multiset.card_add,Multiset.card_sum,Multiset.card_replicate]
    exact Nat.add_sub_of_le (hf _ u.property)
  have hread (u : F) (i : ι) : (code u).count (some i) = u.val i := by
    simp [code,Multiset.count_add,Multiset.count_sum',Multiset.count_replicate]
  let encode : F → Sym (Option ι) N := fun u => ⟨code u,hsize u⟩
  have hinj : Function.Injective encode := by
    intro x y h
    have he : code x = code y := congrArg (fun v : Sym (Option ι) N => v.val) h
    exact Subtype.ext (funext fun i => by rw [← hread x i,← hread y i,he])
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_option] at hc
  calc
    F.card ≤ 2^(Fintype.card ι + 1 + N - 1) := hc.trans (Nat.choose_le_two_pow ..)
    _ ≤ 2^(N+N) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^N := by rw [pow_add,← mul_pow]; rfl

theorem lengths (B : Finset ℂ) (N : ℕ) (F : Finset (B → ℕ))
    (hb : B.card ≤ N) (hf : ∀ u ∈ F, ∑ b, u b ≤ N) : F.card ≤ 4^N :=
  lengths_of_card N F (by simpa only [Fintype.card_coe] using hb) hf

variable {k : ℕ}

/-- Remove only the prescribed final coordinate. -/
def tail (z : Fin (k+1) → ℂ) : Multiset ℂ :=
  Finset.univ.val.map (fun i : Fin k => z i.castSucc)

theorem tail_card (z : Fin (k+1) → ℂ) : (tail z).card = k := by
  simp [tail]

/-- All tuples in a fixed fibre inject into the orderings of the given
multiset. Repeated coordinates can only decrease the count. -/
theorem ordered_fibre (F : Finset (Fin (k+1) → ℂ))
    (hn : ∀ z ∈ F, Variable.Normalized z) {s : Multiset ℂ} (hs : s ∈ F.image tail) :
    (F.filter fun z => tail z = s).card ≤ k.factorial := by
  have hsize : s.card = k := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    exact tail_card z
  let U := F.filter (fun z => tail z = s)
  let forget : U → Orderings k s := fun z =>
    ⟨fun i => z.val i.castSucc,(mem_filter.mp z.property).2⟩
  have hforget : Function.Injective forget := by
    intro x y he
    apply Subtype.ext
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (hn _ (mem_filter.mp x.property).1 (Fin.last k) rfl).trans
        (hn _ (mem_filter.mp y.property).1 (Fin.last k) rfl).symm
    · exact congrFun (congrArg (fun t : Orderings k s => t.val) he) i
  let := orderings_finite hsize
  have he := Nat.card_le_card_of_injective forget hforget
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at he
  refine he.trans ?_
  rw [← orderings_card hsize]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)

theorem ordered (F : Finset (Fin (k+1) → ℂ)) (hn : ∀ z ∈ F, Variable.Normalized z) :
    F.card ≤ k.factorial * (F.image tail).card := by
  have he : F.card = ∑ s ∈ F.image tail, (F.filter fun z => tail z = s).card :=
    card_eq_sum_card_fiberwise (s := F) (f := tail) (t := F.image tail)
      (fun _ hz => mem_image_of_mem _ hz)
  rw [he]
  refine (sum_le_sum (fun s hs => ordered_fibre F hn hs)).trans_eq ?_
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

end Unity.VariableCounting
end
