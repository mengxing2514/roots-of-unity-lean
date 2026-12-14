module

public import UnityRelations.HeightPackingCode
public import UnityRelations.HeightPackingPrime

/-! Adjoining one squarefree axis, and the resulting code for every
squarefree order (including the trivial group). -/

@[expose] public section
noncomputable section

namespace Unity.HeightPacking

open Finset Real Unity.CyclotomicSlice

namespace Code

variable {m q : ℕ} {b : ℝ}

theorem step_logs (C : Code m b) (hq : 0 < q) :
    (∑ z : Fin q × C.J, Real.log (scale q z.1 * C.A z.2)) =
      (Fintype.card (Fin q × C.J) : ℝ) *
        (b + Real.log (((q+1 : ℕ) : ℝ)) / (((q+1 : ℕ) : ℝ) - 1)) := by
  rw [Fintype.sum_prod_type]
  simp only [Real.log_mul (scale_pos q _).ne' (C.pos _).ne', sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum, scale_log_sum, C.logs, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_succ, add_sub_cancel_right]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  field_simp
  ring

def step (C : Code m b) (S : Slice m (q+1)) (hp : (q+1).Prime) (hnd : ¬ (q+1) ∣ m) :
    Code (m * (q+1)) (b + Real.log (((q+1 : ℕ) : ℝ)) / (((q+1 : ℕ) : ℝ) - 1)) where
  I := Fin (q+1) × C.I
  J := Fin q × C.J
  e := C.stepEquiv S
  cardI := by rw [Fintype.card_prod, Fintype.card_fin, C.cardI, Nat.mul_comm]
  cardJ := by
    rw [Fintype.card_prod, Fintype.card_fin, C.cardJ,
      Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hnd).symm, Nat.totient_prime hp,
      Nat.add_sub_cancel, Nat.mul_comm]
  A := fun a => scale q a.1 * C.A a.2
  T := C.across
  ge := fun j => one_le_mul_of_one_le_of_one_le (scale_ge q j.1) (C.ge j.2)
  logs := C.step_logs (by have := hp.two_le; omega)
  sub := by
    rintro x y ⟨i,j⟩
    have he : (fun k => C.T (C.row (x-y) k) j) =
        (fun k => C.T (C.row x k) j - C.T (C.row y k) j) :=
      funext fun k => C.sub (C.row x k) (C.row y k) j
    change contrast q (fun k => C.T (C.row (x-y) k) j) i = _
    rw [he]
    exact contrast_sub q _ _ i
  energy := C.step_energy
  detect := C.step_detect S hnd

theorem of_primes (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Nonempty (Code (∏ p ∈ P, p) (load P)) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [load, sum_empty, prod_empty]
    exact ⟨one⟩
  | @insert p P hmem ih =>
    have hroot := hp p (mem_insert_self _ _)
    have hrest : ∀ a ∈ P, Nat.Prime a := fun a ha => hp a (mem_insert_of_mem ha)
    have hn : 0 < ∏ a ∈ P, a := prod_pos fun a ha => (hrest a ha).pos
    have hnprime : ¬ p ∣ ∏ a ∈ P, a := by
      intro h
      have he := Nat.mem_primeFactors.mpr ⟨hroot, h, hn.ne'⟩
      rw [Nat.primeFactors_prod hrest] at he
      exact hmem he
    obtain ⟨C⟩ := ih hrest
    cases p with
    | zero => exact (Nat.not_prime_zero hroot).elim
    | succ q =>
      rw [prod_insert hmem, Nat.mul_comm, load, sum_insert hmem, add_comm (_ / _ : ℝ)]
      exact ⟨C.step (slice hn hroot) hroot hnprime⟩

theorem exists_squarefree {m : ℕ} (hm : Squarefree m) :
    Nonempty (Code m (load m.primeFactors)) := by
  have h := of_primes m.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
  rwa [Nat.prod_primeFactors_of_squarefree hm] at h

end Code
end Unity.HeightPacking
