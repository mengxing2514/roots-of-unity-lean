module

public import UnityRelations.MiddleScanDefs
public import Mathlib.Data.Multiset.UnionInter

/-! At one step, maximize the combined lengths of two equal sums. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleScan
open Finset
open scoped Classical

@[simp] theorem value_zero : value 0 = 0 := by simp [value]

@[simp] theorem value_add (U V : Row) : value (U+V) = value U + value V := by
  simp [value]

theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → Row) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) := by
  let v : Row →+ ℂ := ⟨⟨value,value_zero⟩,value_add⟩
  exact map_sum v f s

@[simp] theorem value_child (A B : Row) : value (child A B) = value A - value B := by
  unfold child
  rw [value_add,sub_eq_add_neg]
  congr 1
  simp only [value,Multiset.map_map,Function.comp_def,negate,Int.cast_neg,neg_mul,
    Multiset.sum_map_neg]

@[simp] theorem value_digit (u : ℂ) (A : Row) : value (A.map (digit u)) = u * value A := by
  unfold value
  rw [Multiset.map_map,← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro z _
  exact mul_left_comm _ _ _

@[simp] theorem value_restore {p : ℕ} (u : Fin p → ℂ) (T : Fin p → Row) :
    value (restore u T) = ∑ i, u i * value (T i) := by
  simp only [restore,value_sum,value_digit]

@[simp] theorem card_restore {p : ℕ} (u : Fin p → ℂ) (T : Fin p → Row) :
    (restore u T).card = retiredSize T := by
  simp only [restore,retiredSize,Multiset.card_sum,Multiset.card_map]

@[simp] theorem noZero_zero : NoZero 0 :=
  fun _ h hne => (hne (Multiset.le_zero.mp h)).elim

theorem NoZero.mono {U V : Row} (h : NoZero U) (hv : V ≤ U) : NoZero V :=
  fun a ha => h a (ha.trans hv)

private theorem negate_twice (B : Row) : (B.map negate).map negate = B := by
  rw [Multiset.map_map]
  have he : negate ∘ negate = id := by
    funext z
    simp [Function.comp,negate]
  rw [he,Multiset.map_id]

private theorem subchild {A B W : Row} (h : W ≤ child A B) :
    ∃ C ≤ A, ∃ D ≤ B, W = child C D := by
  have hw : W - A ≤ B.map negate := Multiset.sub_le_iff_le_add'.mpr h
  have hd : (W-A).map negate ≤ B := by
    simpa only [negate_twice] using (Multiset.map_le_map (f := negate) hw)
  refine ⟨W ∩ A,Multiset.inter_le_right,(W-A).map negate,hd,?_⟩
  rw [child,negate_twice,add_comm,Multiset.sub_add_inter]

/-- The two matched parts `P`, `R` have equal value. Their unused
complements together, with the second sign reversed, have no zero subsum. -/
theorem match_rows (X U : Row) :
    ∃ P R A B : Row, X = P + A ∧ U = R + B ∧ value P = value R ∧ NoZero (child A B) := by
  let E := (X.powerset.toFinset ×ˢ U.powerset.toFinset).filter
    (fun v => value v.1 = value v.2)
  have hmem (P R : Row) : (P,R) ∈ E ↔ (P ≤ X ∧ R ≤ U) ∧ value P = value R := by
    simp only [E,mem_filter,mem_product,Multiset.mem_toFinset,Multiset.mem_powerset]
  have hne : E.Nonempty := ⟨(0,0),(hmem _ _).mpr ⟨⟨Multiset.zero_le _,Multiset.zero_le _⟩,rfl⟩⟩
  obtain ⟨⟨P,R⟩,hpr,hmax⟩ := E.exists_max_image (fun v => v.1.card + v.2.card) hne
  obtain ⟨⟨hp,hr⟩,he⟩ := (hmem P R).mp hpr
  obtain ⟨A,hA⟩ := Multiset.le_iff_exists_add.mp hp
  obtain ⟨B,hB⟩ := Multiset.le_iff_exists_add.mp hr
  refine ⟨P,R,A,B,hA,hB,he,?_⟩
  intro W hw hn hz
  obtain ⟨C,hc,D,hd,rfl⟩ := subchild hw
  have heq : value C = value D := sub_eq_zero.mp ((value_child C D).symm.trans hz)
  have hh := hmax (P+C,R+D) ((hmem _ _).mpr
    ⟨⟨by rw [hA]; exact Multiset.add_le_add_left hc,
        by rw [hB]; exact Multiset.add_le_add_left hd⟩,by rw [value_add,value_add,he,heq]⟩)
  have hpos := Multiset.card_pos.mpr hn
  simp only [child,Multiset.card_add,Multiset.card_map] at hpos hh
  omega

end Unity.MiddleScan
end
