module

public import UnityRelations.FieldEmbeddingDefs
public import UnityRelations.WeightedFieldRows
public import UnityRelations.HeavyRowsBasic

/-!
Extend a realization of the additive model by one fresh prime.
The row of index zero is the reference row. Differences from that row
are exactly the coordinates used by `Model.step`.
-/

@[expose] public section
noncomputable section
namespace Unity.WeightedField

open Unity.Correlation Unity.FieldAxes Unity.CyclotomicSlice Unity.HeavyRows

variable {D : IntermediateField ℚ ℂ} {m n d : ℕ} {ι : Type} {a : ι → ℂ} {M : Model}

theorem fresh_not_dvd {p : ℕ} (hsq : Squarefree m) (hp : p.Prime)
    (hnm : n * p ∣ m) : ¬ p ∣ n :=
  fun h => Nat.squarefree_iff_prime_squarefree.mp hsq p hp
    ((Nat.mul_dvd_mul_right h p).trans hnm)

namespace Embedding

variable (e : Embedding D n a M) (S : Slice n (d + 1))

/-- Evaluation of the nonzero row coordinates. -/
def axisHom : (Fin d → M.G) →+ ℂ where
  toFun x := ∑ j : Fin d, S.u j.succ * e.emb (x j)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

theorem axisHom_ground (x : Fin d → M.G) : e.axisHom S x ∈ K D (n * (d + 1)) := by
  change (∑ j : Fin d, S.u j.succ * e.emb (x j)) ∈ (K D (n * (d + 1))).toSubfield
  apply Subfield.sum_mem
  intro j _
  let one : R n := ⟨1, one_pow _⟩
  have hu := (S.e (j.succ, one)).property
  rw [S.coe_e, show (one : ℂ) = 1 from rfl, mul_one] at hu
  exact (K D _).mul_mem (F_le_K D _ (mem_F hu))
    (K_mono D (Nat.dvd_mul_right _ _) (e.ground _))

/-- Subtracting the reference row preserves the total, because the
representatives satisfy the relation with all coefficients equal to one. -/
theorem axisHom_diff (hpn : ¬ (d + 1) ∣ n) (y : Fin (d + 1) → M.G) :
    e.axisHom S (fun j => y j.succ - y 0) = ∑ i, S.u i * e.emb (y i) := by
  have hu : ∑ i, S.u i = 0 := by
    simpa only [mul_one] using
      (S.sum_coprime hpn (fun _ => 1) (fun _ => (B n).one_mem)).mpr (fun _ _ => rfl)
  have hz : ∑ i, S.u i * e.emb (y 0) = 0 := by
    rw [← Finset.sum_mul, hu, zero_mul]
  calc
    _ = ∑ i, S.u i * (e.emb (y i) - e.emb (y 0)) := by
      rw [Fin.sum_univ_succ]
      simp [axisHom]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero]

theorem axisHom_injective (hD : Fresh D m) (hn : 0 < n) (hp : (d + 1).Prime)
    (hnm : n * (d + 1) ∣ m) (hpn : ¬ (d + 1) ∣ n) :
    Function.Injective (e.axisHom S) := by
  intro x y he
  have hz : ∑ i, S.u i * e.emb (labels (x - y) i) = 0 := by
    rw [← e.axisHom_diff S hpn]
    simpa only [labels_succ, labels_zero, sub_zero, map_sub] using
      (map_sub (e.axisHom S) x y).trans (sub_eq_zero.mpr he)
  have hc := (hD hn hp hnm hpn S _ (fun i => e.ground (labels (x - y) i))).mp hz
  funext j
  apply sub_eq_zero.mp
  apply e.inj
  simpa only [labels_succ, labels_zero, Pi.sub_apply] using hc j.succ 0

theorem eval_rows (hpn : ¬ (d + 1) ∣ n) {s : Word ι} (hs : On (n * (d + 1)) s)
    (y : Fin (d + 1) → M.G) (hy : ∀ i, e.emb (y i) = (values a (row S s i)).sum) :
    e.axisHom S (fun j => y j.succ - y 0) = (values a s).sum := by
  rw [e.axisHom_diff S hpn y, rows_sum S a hs]
  exact Finset.sum_congr rfl fun i _ => congrArg (S.u i * ·) (hy i)

/-- Adjoin one prime using the kernel prescribed by `Fresh`. -/
def step (hD : Fresh D m) (hn : 0 < n) (hp : (d + 1).Prime)
    (hnm : n * (d + 1) ∣ m) (hpn : ¬ (d + 1) ∣ n) :
    Embedding D (n * (d + 1)) a (M.step d) where
  emb := e.axisHom S
  inj := e.axisHom_injective S hD hn hp hnm hpn
  ground := e.axisHom_ground S
  covers s hs := by
    have hr (i : Fin (d + 1)) := e.covers (row S s i) (row_on S s i)
    let y (i : Fin (d + 1)) := (hr i).choose
    exact ⟨fun j : Fin d => y j.succ - y 0,
      e.eval_rows S hpn hs y (fun i => (hr i).choose_spec)⟩

variable (hD : Fresh D m) (hn : 0 < n) (hp : (d + 1).Prime)
    (hnm : n * (d + 1) ∣ m) (hpn : ¬ (d + 1) ∣ n)

theorem step_apply (x : Fin d → M.G) :
    (e.step S hD hn hp hnm hpn).emb x = ∑ j : Fin d, S.u j.succ * e.emb (x j) :=
  rfl

theorem step_rows {s : Word ι} (hs : On (n * (d + 1)) s) (y : Fin (d + 1) → M.G)
    (hy : ∀ i, e.emb (y i) = (values a (row S s i)).sum) :
    (e.step S hD hn hp hnm hpn).emb (fun j : Fin d => y j.succ - y 0) =
      (values a s).sum :=
  e.eval_rows S hpn hs y hy

/-- All words with the same target have their row sums on the same diagonal
translate of the vector of labels. -/
theorem exists_shift {v : Fin d → M.G} {s : Word ι}
    (hs : Good (n * (d + 1)) a ((e.step S hD hn hp hnm hpn).emb v) s) :
    ∃ x : M.G, ∀ i, (values a (row S s i)).sum = e.emb (x + labels v i) := by
  have hr (i : Fin (d + 1)) := e.covers (row S s i) (row_on S s i)
  let y (i : Fin (d + 1)) := (hr i).choose
  have hy (i) : e.emb (y i) = (values a (row S s i)).sum := (hr i).choose_spec
  have hd : (fun j : Fin d => y j.succ - y 0) = v :=
    (e.step S hD hn hp hnm hpn).inj ((e.step_rows S hD hn hp hnm hpn hs.1 y hy).trans hs.2.1)
  refine ⟨y 0, fun i => ?_⟩
  rw [← hy i, ← hd]
  apply congrArg e.emb
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [labels_zero, add_zero]
  · rw [labels_succ]
    exact (add_sub_cancel _ _).symm

end Embedding
end Unity.WeightedField
