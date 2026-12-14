module

public import UnityRelations.RoughRowsTensor
public import UnityRelations.RowSpaceMulti

@[expose] public section

/-! Each row is obtained by taking all occurrences with the same
first projection. A vanishing subsum there would already vanish in
the original multiset after multiplication by that common projection. -/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Unity.RowSpace
open scoped Classical

def reduce (n d : ℕ) (p : Label) : Label := (proj d n p.1,p.2)

def takeRow (n d : ℕ) (b : ℂ) (L : Multiset Label) : Multiset Label :=
  (L.filter fun p => proj n d p.1 = b).map (reduce n d)

def exceptions (n d : ℕ) (B : Finset ℂ) (L : Multiset Label) : Multiset Label :=
  L.filter fun p => proj n d p.1 ∉ B

variable {n d : ℕ} {L : Multiset Label} {b : ℂ} {M : Multiset ℂ} {B : Finset ℂ}

theorem takeRow_roots (n d : ℕ) (B : Finset ℂ) (L : Multiset Label) (i : B) :
    (takeRow n d i.val L).map Prod.fst = rows n d B (L.map Prod.fst) i := by
  rw [takeRow,rows,Multiset.filter_map,Multiset.map_map,Multiset.map_map]
  rfl

theorem exceptions_roots (n d : ℕ) (B : Finset ℂ) (L : Multiset Label) :
    (exceptions n d B L).map Prod.fst = outside n d B (L.map Prod.fst) := by
  rw [outside,Multiset.filter_map]
  rfl

theorem rows_pow (hc : n.Coprime d) (hr : ∀ z ∈ M, z^(n*d) = 1)
    (i : B) : ∀ z ∈ rows n d B M i, z^d = 1 := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
  exact proj_pow_right hc (hr x (Multiset.mem_filter.mp hx).1)

theorem total_recover (hc : n.Coprime d) (hr : ∀ p ∈ L, p.1^(n*d) = 1)
    (hb : ∀ p ∈ L, proj n d p.1 = b) :
    total L = b * total (L.map (reduce n d)) := by
  rw [total,total,Multiset.map_map,← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun p hp => ?_
  change p.2 • p.1 = b * (p.2 • proj d n p.1)
  rw [Rat.smul_def,Rat.smul_def,mul_left_comm b,← hb p hp,proj_mul_proj hc (hr p hp)]

theorem takeRow_free (hc : n.Coprime d) (hr : ∀ p ∈ L, p.1^(n*d) = 1)
    (hf : NoZero L) (b : ℂ) : NoZero (takeRow n d b L) := by
  intro U hu hne hz
  obtain ⟨P,Q,he,hU⟩ := split_map (reduce n d) hu
  have hP : P ≤ L.filter (fun p => proj n d p.1 = b) := he.symm ▸ le_self_add
  have hL := hP.trans (Multiset.filter_le _ _)
  have hp : P ≠ 0 := fun heq => hne (hU.symm.trans (Multiset.map_eq_zero.mpr heq))
  apply hf P hL hp
  have hm (p) (h : p ∈ P) := (Multiset.mem_filter.mp (Multiset.mem_of_le hP h)).2
  rw [total_recover hc (fun p h => hr p (Multiset.mem_of_le hL h)) hm,hU,hz,mul_zero]

end Unity.RoughRows
end
