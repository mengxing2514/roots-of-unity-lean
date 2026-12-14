module

public import UnityRelations.MiddleScanDefs
public import UnityRelations.RoughSupport

@[expose] public section

noncomputable section
namespace Unity.MiddleAxis

open Finset Unity.RoughConnected Unity.MiddleScan
open scoped Classical

variable {p m d : ℕ} {u : Fin p → ℂ} {L : Row} {z : ℂ}

/-- Split by the current digit and discard just that digit from each root. -/
def rows (m d : ℕ) (u : Fin p → ℂ) (L : Row) (i : Fin p) : Row :=
  (L.filter fun x => proj p (m*d) x.1 = u i).map fun x => (proj (m*d) p x.1, x.2)

theorem mem_rows {i : Fin p} {y : Letter} :
    y ∈ rows m d u L i ↔ ∃ x ∈ L, proj p (m*d) x.1 = u i ∧ (proj (m*d) p x.1,x.2) = y := by
  simp only [rows, Multiset.mem_map, Multiset.mem_filter, and_assoc]

theorem rows_pow (hc : p.Coprime (m*d)) (hL : ∀ x ∈ L, x.1 ^ (p*m*d) = 1)
    (u : Fin p → ℂ) (i : Fin p) : ∀ y ∈ rows m d u L i, y.1 ^ (m*d) = 1 := by
  intro y hy
  obtain ⟨x,hx,_,rfl⟩ := mem_rows.mp hy
  exact proj_pow_right hc (by rw [← Nat.mul_assoc]; exact hL x hx)

theorem digit_proj (hpm : p.Coprime m) (hd : (p*m).Coprime d) (hz : z ^ (p*m*d) = 1) :
    proj p m (proj (p*m) d z) = proj p (m*d) z :=
  Unity.RoughSupport.proj_comp hpm hd hz

theorem rest_proj (hpm : p.Coprime m) (hd : (p*m).Coprime d) (hz : z ^ (p*m*d) = 1) :
    proj m p (proj (p*m) d z) = proj m d (proj (m*d) p z) := by
  have hmd := (Nat.coprime_mul_iff_left.mp hd).2
  have hp : (m*d).Coprime p :=
    (hpm.mul_right (Nat.coprime_mul_iff_left.mp hd).1).symm
  have h₁ := Unity.RoughSupport.proj_comp hpm.symm
    (show (m*p).Coprime d by rwa [Nat.mul_comm m p])
    (z := z) (by rwa [Nat.mul_comm m p])
  have h₂ := Unity.RoughSupport.proj_comp hmd hp
    (z := z) (by rwa [Nat.mul_comm (m*d) p, ← Nat.mul_assoc])
  rw [Nat.mul_comm m p, Nat.mul_comm p d] at h₁
  exact h₁.trans h₂.symm

theorem rows_cons (m d : ℕ) (u : Fin p → ℂ) (x : Letter) (L : Row) (i : Fin p) :
    rows m d u (x ::ₘ L) i = (if proj p (m*d) x.1 = u i then
      {(proj (m*d) p x.1,x.2)} else 0) + rows m d u L i := by
  by_cases h : proj p (m*d) x.1 = u i <;> simp [rows, h, Multiset.singleton_add]

theorem enumerate [NeZero p] {w : ℂ} (hw : IsPrimitiveRoot w p)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin p), ∀ i, u i = w ^ (e i).val := by
  have h (i : Fin p) : ∃ j : Fin p, u i = w ^ j.val := by
    obtain ⟨j,hj,he⟩ := hw.eq_pow_of_pow_eq_one (hu i)
    exact ⟨⟨j,hj⟩,he.symm⟩
  choose f hf using h
  have hinj : Function.Injective f := fun i j h => hi (by rw [hf i, hf j, h])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),hf⟩

theorem exists_digit (hp : p.Prime) (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u)
    {x : ℂ} (hx : x ^ p = 1) : ∃ i, x = u i := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hw := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨e,he⟩ := enumerate hw hu hi
  obtain ⟨j,hj,hx'⟩ := hw.eq_pow_of_pow_eq_one hx
  exact ⟨e.symm ⟨j,hj⟩, by rw [he,e.apply_symm_apply]; exact hx'.symm⟩

theorem restore_rows (hp : p.Prime) (hc : p.Coprime (m*d))
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) (hL : ∀ x ∈ L, x.1 ^ (p*m*d) = 1) :
    restore u (rows m d u L) = L := by
  induction L using Multiset.induction_on with
  | empty => simp [restore,rows]
  | cons x L ih =>
    have hx : x.1 ^ (p*(m*d)) = 1 := by
      rw [← Nat.mul_assoc]
      exact hL _ (Multiset.mem_cons_self ..)
    obtain ⟨j,hj⟩ := exists_digit hp hu hi (proj_pow hc hx)
    have he : (∑ i, (if proj p (m*d) x.1 = u i then
          ({(proj (m*d) p x.1,x.2)} : Row) else 0).map (digit (u i))) = {x} := by
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · rw [ite_eq_left hj, Multiset.map_singleton]
        simp only [digit, ← hj, proj_mul_proj hc hx, Prod.mk.eta]
      · intro i _ hij
        rw [ite_eq_right (fun h => hij (hi (h.symm.trans hj))), Multiset.map_zero]
    simp only [restore, rows_cons, Multiset.map_add, sum_add_distrib]
    rw [he]
    change {x} + restore u (rows m d u L) = _
    rw [ih (fun y hy => hL y (Multiset.mem_cons_of_mem hy)), Multiset.singleton_add]

end Unity.MiddleAxis
end
