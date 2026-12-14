module

public import UnityRelations.AdjacentTests
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Greedy finite cover by shifts. The local bound uses actual adjacent
digits in cyclic axes rather than arbitrary pairs of points. -/
namespace Unity.ShiftCover

open Finset CyclotomicBox
open scoped Classical BigOperators
noncomputable section

section Greedy

variable {I T : Type*} [Fintype T] [Nonempty T] (hit : I → T → Prop)

theorem one_step (U : Finset I) (q : ℝ)
    (h : ∀ i ∈ U, q * Fintype.card T ≤ ((univ.filter (hit i)).card : ℝ)) :
    ∃ t : T, ((U.filter (fun i => ¬ hit i t)).card : ℝ) ≤ (1 - q) * U.card := by
  let C (t : T) := U.filter (fun i => hit i t)
  have H : q * U.card * Fintype.card T ≤ ∑ t, ((C t).card : ℝ) := by
    calc
      _ = ∑ _i ∈ U, q * Fintype.card T := by simp [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ U, ((univ.filter (hit i)).card : ℝ) := sum_le_sum h
      _ = _ := by
        simp only [C,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        exact sum_comm
  by_contra! hc
  have ht (t : T) : ((C t).card : ℝ) < q * U.card := by
    have hpart : (C t).card + (U.filter (fun i => ¬ hit i t)).card = U.card :=
      card_filter_add_card_filter_not (s := U) (fun i => hit i t)
    have hpart' : (((C t).card : ℝ) + (U.filter (fun i => ¬ hit i t)).card) = U.card := by
      exact_mod_cast hpart
    linarith only [hpart',hc t]
  have H' : (∑ t : T, ((C t).card : ℝ)) < q * U.card * Fintype.card T := by
    have hh := Finset.sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset T).Nonempty)
      (fun t _ => ht t)
    simpa [sum_const,nsmul_eq_mul,mul_comm (q * U.card)] using hh
  exact H'.not_ge H

theorem after_steps (U : Finset I) (q : ℝ) (hq : q ≤ 1)
    (h : ∀ i ∈ U, q * Fintype.card T ≤ ((univ.filter (hit i)).card : ℝ)) (r : ℕ) :
    ∃ a : Fin r → T, ((U.filter (fun i => ∀ j : Fin r, ¬ hit i (a j))).card : ℝ) ≤
      (1 - q)^r * U.card := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih
    let V := U.filter (fun i => ∀ j : Fin r, ¬ hit i (a j))
    obtain ⟨t,ht⟩ := one_step hit V q (fun i hi => h i (mem_filter.mp hi).1)
    let b : Fin (r+1) → T := Fin.cons t a
    refine ⟨b,?_⟩
    have he : U.filter (fun i => ∀ j : Fin (r+1), ¬ hit i (b j)) =
        V.filter (fun i => ¬ hit i t) := by
      ext i
      simp [V,b,Fin.forall_fin_succ,and_assoc,and_left_comm]
      tauto
    rw [he,pow_succ',mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq))

theorem cover (U : Finset I) (q : ℝ) (_hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ i ∈ U, q * Fintype.card T ≤ ((univ.filter (hit i)).card : ℝ))
    (r : ℕ) (hr : Real.exp (-(r : ℝ)*q) * U.card < 1) :
    ∃ a : Fin r → T, ∀ i ∈ U, ∃ j, hit i (a j) := by
  obtain ⟨a,ha⟩ := after_steps hit U q hq' h r
  have he : 1 - q ≤ Real.exp (-q) := by simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-q)
  have hp : (1 - q)^r ≤ Real.exp (-(r : ℝ)*q) := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hq') he r
    simpa [← Real.exp_nat_mul,mul_neg,neg_mul] using h
  have hz := ha.trans_lt ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_lt hr)
  refine ⟨a,fun i hi => ?_⟩
  by_contra! hc
  have H : 0 < (U.filter (fun i => ∀ j : Fin r, ¬ hit i (a j))).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩
  have H' : (1 : ℝ) ≤ ((U.filter (fun i => ∀ j : Fin r, ¬ hit i (a j))).card : ℝ) := by exact_mod_cast H
  exact hz.not_ge H'

end Greedy

def interval (n a b : ℕ) : Finset (Fin (n+1)) :=
  univ.filter (fun x => b ≤ x.val ∧ x.val < b + a)

theorem interval_card {n a b : ℕ} (h : b+a ≤ n+1) : (interval n a b).card = a := by
  classical
  trans (range a).card
  swap
  · exact card_range a
  refine Finset.card_bij (s := interval n a b) (t := range a) (fun (x : Fin (n+1)) _ => x.val-b) ?_ ?_ ?_
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_range.mpr (by omega)
  · intro x hx y hy e
    apply Fin.ext
    have h₁ := (mem_filter.mp hx).2.1
    have h₂ := (mem_filter.mp hy).2.1
    omega
  · intro x hx
    have hx' := mem_range.mp hx
    refine ⟨⟨x+b,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> simp
    omega

-- Works even when the chosen translation wraps around the prime axis.
theorem local_coverage {n a b : ℕ} (ha : 0 < a) (h : b+a ≤ n+1) (j : Fin n) :
    a-1 ≤ ((univ : Finset (Fin (n+1))).filter (fun s =>
      j.castSucc - s ∈ interval n a b ∧ j.succ - s ∈ interval n a b)).card := by
  classical
  -- Define the map on the actual finite interval, ensuring there is no
  -- invalid off-domain Fin constructor.
  have hs (x : ℕ) (hx : x ∈ range (a-1)) : b+x < n+1 := by
    have := mem_range.mp hx
    omega
  refine Finset.card_range (a-1) ▸ Finset.card_le_card_of_injOn
    (fun x => j.castSucc - ⟨(b+x)%(n+1),Nat.mod_lt _ (by omega)⟩) ?_ ?_
  · intro x hx
    have hxb := hs x hx
    have hx' := mem_range.mp hx
    simp only [Finset.mem_coe]
    change j.castSucc - ⟨(b+x)%(n+1),_⟩ ∈ _
    have hv : (⟨(b+x)%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) = ⟨b+x,hxb⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hxb)
    rw [hv,mem_filter]
    refine ⟨mem_univ _,?_⟩
    have he : (j.succ : Fin (n+1)) = j.castSucc + 1 := by
      apply Fin.ext
      simp
    rw [sub_sub_cancel,he, add_comm j.castSucc,add_sub_assoc,sub_sub_cancel]
    have h1 : ((1 : Fin (n+1)) + ⟨b+x,hxb⟩).val = b+x+1 := by
      change ((1%(n+1) + (b+x))%(n+1)) = b+x+1
      have h' : 1+(b+x) < n+1 := by omega
      have hn : 1 < n+1 := by have := j.isLt; omega
      rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt h',Nat.add_comm 1]
    simp only [interval,mem_filter,mem_univ,true_and,h1]
    omega
  · intro x hx y hy e
    have e' := congrArg Fin.val (sub_right_injective e)
    change (b+x)%(n+1) = (b+y)%(n+1) at e'
    rw [Nat.mod_eq_of_lt (hs x hx),Nat.mod_eq_of_lt (hs y hy)] at e'
    omega

end
end Unity.ShiftCover
