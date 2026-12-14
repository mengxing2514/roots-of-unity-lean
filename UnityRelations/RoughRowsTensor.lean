module

public import UnityRelations.RoughRowsDefs
public import UnityRelations.RoughConnectedTensor
public import Mathlib.Data.Multiset.Fintype

@[expose] public section

/-! A rational linear operator on the first projection can be applied
to every occurrence in a relation of total one. -/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Unity.RowSpace Finset
open scoped Classical

abbrev Label := ℂ × ℚ

def transformed (n d : ℕ) (l : ℂ →ₗ[ℚ] ℂ) (z : ℂ) : ℂ :=
  l (proj n d z) * proj d n z

def applied (n d : ℕ) (l : ℂ →ₗ[ℚ] ℂ) (L : Multiset Label) : ℂ :=
  (L.map fun p => (p.2 : ℂ) * transformed n d l p.1).sum

variable {n d : ℕ} {L : Multiset Label}

theorem applied_cons (n d : ℕ) (l : ℂ →ₗ[ℚ] ℂ) (p : Label) (L : Multiset Label) :
    applied n d l (p ::ₘ L) = (p.2 : ℂ) * transformed n d l p.1 + applied n d l L := by
  rw [applied,Multiset.map_cons,Multiset.sum_cons]
  rfl

private theorem sum_occurrences (L : Multiset Label) (f : Label → ℂ) :
    (∑ i : L, f i.fst) = (L.map f).sum := by
  rw [sum_eq_multiset_sum,Multiset.map_univ L f]

theorem applied_zero (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hr : ∀ p ∈ L, p.1 ^ (n*d) = 1) (hz : total L = 0) (l : ℂ →ₗ[ℚ] ℂ) :
    applied n d l L = 0 := by
  let x (i : L) := proj n d i.fst.1
  let y (i : L) := proj d n i.fst.1
  let c (i : L) := i.fst.2
  have hp (i : L) : i.fst.1 ^ (n*d) = 1 := hr i.fst Multiset.coe_mem
  have hx (i : L) : x i ^ n = 1 := proj_pow hc (hp i)
  have hy (i : L) : y i ^ d = 1 := proj_pow_right hc (hp i)
  have he : (∑ i : L, (c i : ℂ) * (x i * y i)) = 0 := by
    calc
      _ = ∑ i : L, (i.fst.2 : ℂ) * i.fst.1 := sum_congr rfl fun i _ => by
        rw [show x i * y i = i.fst.1 from proj_mul_proj hc (hp i)]
      _ = total L := by
        simpa only [total,Rat.smul_def] using sum_occurrences L (fun p => (p.2 : ℂ)*p.1)
      _ = _ := hz
  unfold applied
  rw [← sum_occurrences]
  exact tensor_sum hn hd hc hx hy c he l

theorem applied_one (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hr : ∀ p ∈ L, p.1 ^ (n*d) = 1) (hz : total L = 1) (l : ℂ →ₗ[ℚ] ℂ) :
    applied n d l L = l 1 := by
  let p : Label := (1,-1)
  have hr' : ∀ q ∈ p ::ₘ L, q.1 ^ (n*d) = 1 := by
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq
    · exact one_pow _
    · exact hr q hq
  have hz' : total (p ::ₘ L) = 0 := by
    have he : total (p ::ₘ L) = (-1 : ℚ) • (1 : ℂ) + total L := by
      rw [total,Multiset.map_cons,Multiset.sum_cons]
      rfl
    rw [he,hz]
    simp
  have hh := applied_zero hn hd hc hr' hz' l
  simp only [applied_cons,p,transformed,proj_one,mul_one,Rat.cast_neg,Rat.cast_one,
    neg_one_mul] at hh
  exact add_left_cancel (hh.trans (neg_add_cancel _).symm)

end Unity.RoughRows
end
