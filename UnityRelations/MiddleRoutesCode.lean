module

public import UnityRelations.MiddleRoutesFare

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

open Real

variable {τ : Type} [Fintype τ] {p m : ℕ} {u : Fin p → ℂ} {E : τ → Multiset ℂ}

abbrev Code (m : ℕ) (u : Fin p → ℂ) (E : τ → Multiset ℂ) :=
  ∀ (t : τ) (i : Fin p), ↥(bucket m u (E t) i) → Fin p

def charge (m : ℕ) (u : Fin p → ℂ) (E : τ → Multiset ℂ) (f : Code m u E) : ℝ :=
  ∑ t, ∑ i, ∑ x : bucket m u (E t) i, fare i (f t i x)

def targets (m : ℕ) (u : Fin p → ℂ) (E : τ → Multiset ℂ)
    (f : Code m u E) (j : Fin p) (t : τ) : Multiset ℂ :=
  ∑ i, alloc (bucket m u (E t) i) (f t i) j

omit [Fintype τ] in
theorem target_total (f : Code m u E) (t : τ) :
    (∑ j, targets m u E f j t) = ∑ i, bucket m u (E t) i := by
  unfold targets
  rw [sum_comm]
  exact sum_congr rfl fun i _ => alloc_total _ _

theorem target_mass (hp : p.Prime) (hc : p.Coprime m)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u)
    (hE : ∀ t, ∀ x ∈ E t, x ^ (p*m) = 1) (f : Code m u E) :
    (∑ j, mass (targets m u E f j)) = mass E := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← Multiset.card_sum,target_total,Multiset.card_sum]
  exact bucket_card hp hc hu hi (hE t)

omit [Fintype τ] in
theorem target_pow (hc : p.Coprime m) (hE : ∀ t, ∀ x ∈ E t, x ^ (p*m) = 1)
    (f : Code m u E) (j : Fin p) (t : τ) : ∀ x ∈ targets m u E f j t, x ^ m = 1 := by
  intro x hx
  have h : targets m u E f j t ≤ ∑ i, bucket m u (E t) i := by
    rw [← target_total f t]
    exact single_le_sum (fun _ _ => Multiset.zero_le _) (mem_univ j)
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp (Multiset.mem_of_le h hx)
  exact bucket_pow hc (hE t) u i x hi

private theorem slot_partition (M : Multiset ℂ) (i : Fin p) :
    (∑ f : M → Fin p, exp (-(∑ x, fare i (f x)))) ≤ exp (M.card * (2 * decay i)) := by
  have h := exp_cost_pi (ι := ↥M) (κ := fun _ => Fin p)
    (fun _ j => fare i j) (fun _ => 2 * decay i) (fun _ => fare_sum i)
  rw [sum_const,card_univ,Multiset.card_coe,nsmul_eq_mul] at h
  exact h

theorem partition_bound [NeZero p] (hs : Monotone (N m E u)) (ht : ∑ i, N m E u i = mass E) :
    ∑ f : Code m u E, exp (-charge m u E f) ≤ exp (4 * (mass E : ℝ) / p) := by
  let b (t : τ) (i : Fin p) := (bucket m u (E t) i).card * (2 * decay i)
  let c (t : τ) (i : Fin p) (f : ↥(bucket m u (E t) i) → Fin p) :=
    ∑ x, fare i (f x)
  have one (t : τ) (i : Fin p) : ∑ f, exp (-c t i f) ≤ exp (b t i) :=
    slot_partition (bucket m u (E t) i) i
  have h := exp_cost_pi
    (κ := fun t : τ => ∀ i, ↥(bucket m u (E t) i) → Fin p)
    (fun t f => ∑ i, c t i (f i)) (fun t => ∑ i, b t i)
    (fun t => exp_cost_pi (c t) (b t) (one t))
  refine h.trans (exp_le_exp.mpr ?_)
  rw [sum_comm]
  calc
    _ = 2 * ∑ i, decay i * N m E u i := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold b
      rw [← Finset.sum_mul,← Nat.cast_sum,bucket_N]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (weight_le hs ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      ring

end Unity.MiddleRoutes
end
