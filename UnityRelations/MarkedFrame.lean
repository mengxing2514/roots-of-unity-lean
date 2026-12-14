module

public import UnityRelations.MarkedRows
public import UnityRelations.CyclotomicSlice

@[expose] public section

/-! Put row zero at the identity by a common rotation of the new roots. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Unity.CyclotomicSlice
open scoped Classical

variable {n d : ℕ}

def rotateRoots (m : ℕ) {b : ℂ} (hb : b ^ m = 1) (h : b ≠ 0) : R m ≃ R m where
  toFun x := ⟨b⁻¹ * x.val, by rw [mul_pow, inv_pow, hb, x.property, inv_one, one_mul]⟩
  invFun x := ⟨b * x.val, by rw [mul_pow, hb, x.property, one_mul]⟩
  left_inv x := Subtype.ext (mul_inv_cancel_left₀ h _)
  right_inv x := Subtype.ext (inv_mul_cancel_left₀ h _)

/-- A fresh prime produces the normalised decomposition needed by both constructions. -/
def frame (hn : 0 < n) (he : Even n) (hp : (d + 1).Prime) (hnd : ¬ (d + 1) ∣ n) :
    Frame n d := by
  let S := slice hn hp
  let b := S.u 0
  have hpow : b ^ (n * (d + 1)) = 1 := by
    let x : R n := ⟨1, one_pow _⟩
    have h := (S.e (0, x)).property
    rw [S.coe_e, show x.val = 1 from rfl, mul_one] at h
    exact h
  have hb : b ≠ 0 := RootColour.IsRoot.ne_zero ⟨_, Nat.mul_pos hn hp.pos, hpow⟩
  let T : Slice n (d + 1) :=
    { u := fun i => b⁻¹ * S.u i
      e := S.e.trans (rotateRoots _ hpow hb)
      coe_e := by
        intro i x
        change b⁻¹ * (S.e (i, x)).val = _
        rw [S.coe_e, mul_assoc]
      sum_coprime := by
        intro hd y hy
        simp only [mul_assoc, ← Finset.mul_sum, mul_eq_zero, inv_ne_zero hb, false_or]
        exact S.sum_coprime hd y hy
      sum_dvd := fun h => (hnd h).elim }
  exact ⟨T, inv_mul_cancel₀ hb, hn, he, hnd, ⟨0, Nat.lt_of_succ_lt_succ hp.one_lt⟩⟩

end Unity.Marked
end
