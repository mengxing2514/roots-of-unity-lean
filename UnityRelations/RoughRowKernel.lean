module

public import UnityRelations.CyclotomicMixed
public import UnityRelations.CyclotomicProduct
public import UnityRelations.ColourTransfer

@[expose] public section

/-! The exact ways in which cyclotomic independence put differences of
array records in the projected high–low lattice. -/
namespace Unity.RoughRowKernel

open Finset Matrix CyclotomicBox CyclotomicLattice
open QL QL.Euclid QL.CoordinateProjector QL.CoordinateReduction QL.TensorLift
open scoped BigOperators Classical Pointwise
noncomputable section

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (n : P → ℕ) (m : Q → ℕ)

theorem missing_basis (hp : ∀ p, (n p+1).Prime)
    (hco : ∀ p q, p ≠ q → (n p+1).Coprime (n q+1)) (a : I n) :
    LinearIndepOn ℚ (PrimeCycle.value n) {t : I n | ∀ p, t p ≠ a p} := by
  let S : Set (I n) := {t | ∀ p, t p ≠ a p}
  let b (t : S) : BasisDigits n := fun p => (t.val p - a p).pred
    (fun h => t.property p (sub_eq_zero.mp h))
  have hb (t : S) : short n (b t) = t.val - a := by
    funext p
    exact Fin.succ_pred _ _
  have hi : Function.Injective b := by
    intro t u he
    apply Subtype.ext
    simpa only [hb,sub_left_inj] using congrArg (short n) he
  have vind : LinearIndependent ℚ (fun t : S => PrimeCycle.value n (short n (b t))) :=
    (CyclotomicRank.short_independent n hp hco).comp b hi
  have he (t : S) : PrimeCycle.value n a * PrimeCycle.value n (short n (b t)) =
      PrimeCycle.value n t.val := by rw [hb,← RelationAxes.value_add,add_sub_cancel]
  change LinearIndependent ℚ (fun t : S => PrimeCycle.value n t.val)
  let _ := Fintype.ofFinite S
  apply Fintype.linearIndependent_iff.mpr
  intro f hf j
  simp_rw [← he,Algebra.smul_def,mul_left_comm (algebraMap ℚ ℂ (f _)),← Finset.mul_sum] at hf
  have h := (mul_eq_zero.mp hf).resolve_left (PrimeCycle.root n a).property.ne_zero
  apply Fintype.linearIndependent_iff.mp vind f _ j
  simpa only [Algebra.smul_def] using h

def wholeInt (j l : I m) : ℤ :=
  ∏ q, (((m q+1:ℕ):ℤ) * (if j q=l q then 1 else 0)-1)

omit [DecidableEq Q] in
theorem wholeInt_cast (j l : I m) : (wholeInt m j l : ℝ) = whole m j l := by
  rw [whole_apply]
  unfold wholeInt
  push_cast
  apply prod_congr rfl
  intro q _
  by_cases h : j q = l q <;> simp [h]

theorem wholeInt_column (j l : I m) :
    wholeInt m j l = ∑ b : BasisDigits m, coeff m l b * wholeInt m j (short m b) := by
  have h := whole_column m j l
  simp only [← wholeInt_cast m] at h
  exact_mod_cast h

def projected (c : I n → I m → ℤ) : CyclotomicMixed.T n m :=
  WithLp.toLp 2 (fun ij => CyclotomicProjected.projection m (intCoord (c ij.1)) ij.2)

omit [Fintype P] [DecidableEq P] in
theorem projected_row (c : I n → I m → ℤ) (i : I n) :
    row (projected n m c) i = CyclotomicProjected.projection m (intCoord (c i)) := rfl

omit [Fintype P] [DecidableEq P] in
theorem projected_sub (c d : I n → I m → ℤ) :
    projected n m (c-d) = projected n m c - projected n m d := by
  apply WithLp.ofLp_injective 2
  funext ⟨i,j⟩
  have h : intCoord ((c-d) i) = intCoord (c i) - intCoord (d i) := by
    apply WithLp.ofLp_injective 2
    funext k
    exact Int.cast_sub _ _
  exact congrArg (fun z : V m => z j) (h ▸ (CyclotomicProjected.projection m).map_sub
      (intCoord (c i)) (intCoord (d i)))

theorem projected_mixed (c : I n → I m → ℤ)
    (hp : ∀ p, (Sum.elim m n p+1).Prime)
    (hco : ∀ p q, p ≠ q → (Sum.elim m n p+1).Coprime (Sum.elim m n q+1))
    (hzero : ∑ j, ∑ i, (c i j : ℂ) * (PrimeCycle.value m j * PrimeCycle.value n i) = 0) :
    projected n m c ∈ CyclotomicMixed.mixed n m := by
  have hi (j : I m) (i : I n) :
      ((∑ l, wholeInt m j l * c i l : ℤ) : ℝ) =
        (CyclotomicProjected.denom m) * projected n m c (i,j) := by
    change _ = (CyclotomicProjected.denom m) * (CyclotomicProjected.projection m (intCoord (c i))) j
    rw [CyclotomicProjected.projection_coordinate,mul_inv_cancel_left₀ (CyclotomicProjected.denom_pos m).ne']
    simp only [Int.cast_sum,Int.cast_mul,wholeInt_cast,Matrix.mulVec,dotProduct]
    rfl
  have hTotal (j : I m) : PrimeCycle.total n (fun i => ∑ l, wholeInt m j l * c i l) = 0 := by
    have h := CyclotomicProduct.tested_relation m n (fun l i => c i l)
      (fun b => wholeInt m j (short m b)) hp hco hzero
    convert h using 2
    funext i
    unfold canonical
    rw [sum_congr rfl (fun l _ => congrArg (· * c i l) (wholeInt_column m j l))]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  have hA : projected n m c ∈ tensorBy (vecTensor (I n) (I m)) integers (CyclotomicProjected.lattice m) := by
    apply (tensor_ambient_rows _ _).mpr
    intro i
    rw [projected_row,CyclotomicProjected.projection_eq]
    exact ⟨_,(intCoord_mem _).mpr ⟨c i,rfl⟩,rfl⟩
  have hker : TensorLift.op (whole n) (projected n m c) = 0 := by
    apply WithLp.ofLp_injective 2
    funext ⟨i,j⟩
    change (∑ k, whole n i k * projected n m c (k,j)) = 0
    have hh := (total_mem_lattice n (fun p => hp (.inr p))
      (fun p q h => hco (.inr p) (.inr q) (Sum.inr_injective.ne h)) _ (hTotal j)).2
    have H := congrArg (fun v : V n => v i) (show projLinear n (intCoord
      (fun k => ∑ l, wholeInt m j l * c k l)) = 0 from hh)
    change (∑ k, whole n i k * ((∑ l, wholeInt m j l * c k l : ℤ) : ℝ)) = 0 at H
    simp_rw [hi j,← mul_left_comm (CyclotomicProjected.denom m),
      ← Finset.mul_sum] at H
    exact (mul_eq_zero.mp H).resolve_left (CyclotomicProjected.denom_pos m).ne'
  unfold CyclotomicMixed.mixed
  change _ ∈ tensorBy (vecTensor (I n) (I m)) (TensorLift.restrict (whole n) integers)
    (CyclotomicProjected.lattice m)
  rw [tensor_restrict _ _ integers_lat (CyclotomicProjected.lattice_discrete m)]
  exact ⟨hA,hker⟩

end
end Unity.RoughRowKernel
