module

public import UnityRelations.HeightTailDefs
public import UnityRelations.VariableCounting
public import UnityRelations.RoughRowsRecover
public import UnityRelations.RowSpacePeel

/-!
Assemble the middle and low factors by the high root. All maps operate
on occurrences, so repeated entries keep their individual coefficients.
-/

@[expose] public section
noncomputable section

namespace Unity.HeightTail
open Finset Unity.RoughConnected Unity.VariableCounting
open scoped Classical

variable {a b d k : ℕ} {x : ℂ} {z : Fin (k+1) → ℂ} {B : Finset ℂ} {T : Multiset ℂ}

def coarse (a b d : ℕ) (z : Fin (k+1) → ℂ) : Multiset ℂ :=
  (tail z).map (proj (a*b) d)

def tags (a b : ℕ) (T : Multiset ℂ) : Finset ℂ :=
  T.toFinset.image (proj a b)

def tag (a b d : ℕ) (x : ℂ) : ℂ := proj a b (proj (a*b) d x)

def rest (a b d : ℕ) (x : ℂ) : ℂ :=
  proj b a (proj (a*b) d x) * proj d (a*b) x

theorem tag_mul_rest (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hx : x ^ (a*b*d) = 1) : tag a b d x * rest a b d x = x := by
  rw [tag, rest, ← mul_assoc, proj_mul_proj hab (proj_pow hd hx), proj_mul_proj hd hx]

theorem rest_pow (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hx : x ^ (a*b*d) = 1) : rest a b d x ^ (b*d) = 1 := by
  rw [rest, mul_pow, pow_mul, proj_pow_right hab (proj_pow hd hx), one_pow,
    pow_mul' (proj d (a*b) x), proj_pow_right hd hx, one_pow, one_mul]

theorem proj_rest (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hx : x ^ (a*b*d) = 1) :
    proj b d (rest a b d x) = proj b a (proj (a*b) d x) :=
  proj_of_mul (Nat.coprime_mul_iff_left.mp hd).2
    (proj_pow_right hab (proj_pow hd hx)) (proj_pow_right hd hx)

theorem coarse_card (a b d : ℕ) (z : Fin (k+1) → ℂ) : (coarse a b d z).card = k := by
  rw [coarse, Multiset.card_map, tail_card]

theorem coarse_root (hd : (a*b).Coprime d) (hr : ∀ i, z i ^ (a*b*d) = 1) :
    ∀ x ∈ coarse a b d z, x ^ (a*b) = 1 := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
  exact proj_pow hd (hr i.castSucc)

theorem tags_root (hab : a.Coprime b) (hr : ∀ x ∈ T, x ^ (a*b) = 1) (i : tags a b T) :
    i.val ^ a = 1 := by
  obtain ⟨w, hw, he⟩ := mem_image.mp i.property
  rw [← he]
  exact proj_pow hab (hr _ (Multiset.mem_toFinset.mp hw))

theorem mid_root (hab : a.Coprime b) (hr : ∀ x ∈ T, x ^ (a*b) = 1)
    (i : tags a b T) : ∀ x ∈ RoughRows.rows a b (tags a b T) T i, x ^ b = 1 := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
  exact proj_pow_right hab (hr _ (Multiset.mem_filter.mp hw).1)

theorem mid_card (a b : ℕ) (T : Multiset ℂ) :
    (∑ i, (RoughRows.rows a b (tags a b T) T i).card) = T.card := by
  have h := RoughRows.length_eq a b (tags a b T) T
  have ho : RoughRows.outside a b (tags a b T) T = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨hx, hn⟩ := Multiset.mem_filter.mp hx
    exact hn (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hx))
  rw [ho, Multiset.card_zero, zero_add] at h
  simpa only [RoughRows.rows_card] using h

def positions (a b d : ℕ) (z : Fin (k+1) → ℂ) (u : ℂ) : Finset (Fin k) :=
  univ.filter fun j : Fin k => tag a b d (z j.castSucc) = u

def packet (a b d : ℕ) (B : Finset ℂ) (z : Fin (k+1) → ℂ) (i : B) : Multiset ℂ :=
  (positions a b d z i.val).val.map (fun j => rest a b d (z j.castSucc))

def unpack (B : Finset ℂ) (M : B → Multiset ℂ) : Multiset ℂ :=
  ∑ i : B, (M i).map (fun y => i.val * y)

theorem tag_mem (he : coarse a b d z = T) (j : Fin k) :
    tag a b d (z j.castSucc) ∈ tags a b T := by
  subst T
  apply mem_image_of_mem
  apply Multiset.mem_toFinset.mpr
  exact Multiset.mem_map.mpr ⟨z j.castSucc, Multiset.mem_map.mpr ⟨j, mem_univ j, rfl⟩, rfl⟩

theorem sum_positions {A : Type} [AddCommMonoid A] (he : coarse a b d z = T) (f : Fin k → A) :
    (∑ i : tags a b T, ∑ j ∈ positions a b d z i.val, f j) = ∑ j, f j := by
  rw [sum_coe_sort (tags a b T) (fun x => ∑ j ∈ positions a b d z x, f j)]
  exact sum_fiberwise_of_maps_to (g := fun j : Fin k => tag a b d (z j.castSucc))
    (fun j _ => tag_mem he j) f

private theorem singles (J : Finset (Fin k)) (f : Fin k → ℂ) :
    J.val.map f = ∑ i ∈ J, ({f i} : Multiset ℂ) := by
  rw [← Multiset.sum_map_singleton (J.val.map f), Multiset.map_map, sum_eq_multiset_sum]
  rfl

theorem unpack_packet (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hr : ∀ i, z i ^ (a*b*d) = 1) (he : coarse a b d z = T) :
    unpack (tags a b T) (packet a b d (tags a b T) z) = tail z := by
  unfold unpack tail
  rw [singles, ← sum_positions he]
  apply sum_congr rfl
  intro i _
  rw [packet, Multiset.map_map, singles]
  apply sum_congr rfl
  intro j hj
  change ({i.val * rest a b d (z j.castSucc)} : Multiset ℂ) = _
  rw [← (mem_filter.mp hj).2, tag_mul_rest hab hd (hr j.castSucc)]

theorem packet_mid (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hr : ∀ i, z i ^ (a*b*d) = 1) (he : coarse a b d z = T) (i : tags a b T) :
    (packet a b d (tags a b T) z i).map (proj b d) =
      RoughRows.rows a b (tags a b T) T i := by
  subst T
  let u := i.val
  change ((positions a b d z u).val.map (fun j => rest a b d (z j.castSucc))).map (proj b d) =
    ((coarse a b d z).filter (fun w => proj a b w = u)).map (proj b a)
  rw [Multiset.map_map, coarse, tail, Multiset.map_map, Multiset.filter_map, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro j _
  exact proj_rest hab hd (hr j.castSucc)

end Unity.HeightTail
