module

public import UnityRelations.BoundaryMatrix

@[expose] public section

/-! Transport the finite Boolean cube indexed by prime subtypes to the
weighted-boundary theorem on finite sets of natural primes. -/
namespace Unity.BoundaryTransport

open Finset BoundaryMatrix
open scoped Classical BigOperators
noncomputable section

variable (H : Finset ℕ)

abbrev P := ↥H
def n (p : P H) := p.val - 1
def toNat : P H ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
def imageSet (U : Finset (P H)) : Finset ℕ := U.map (toNat H)
def imageFamily (F : Finset (Finset (P H))) : Finset (Finset ℕ) :=
  F.image (imageSet H)

theorem imageSet_injective : Function.Injective (imageSet H) := Finset.map_injective _

theorem mem_image_iff (S : Finset (P H)) (F : Finset (Finset (P H))) :
    imageSet H S ∈ imageFamily H F ↔ S ∈ F := by
  simp [imageFamily, (imageSet_injective H).eq_iff]

theorem imageSet_subset (S : Finset (P H)) : imageSet H S ⊆ H := by
  intro q hq
  obtain ⟨p,_,rfl⟩ := mem_map.mp hq
  exact p.property

theorem family_subset (F : Finset (Finset (P H))) : imageFamily H F ⊆ H.powerset := by
  intro S hS
  obtain ⟨T,_,rfl⟩ := mem_image.mp hS
  exact mem_powerset.mpr (imageSet_subset H T)

theorem imageSet_univ : imageSet H (univ : Finset (P H)) = H := by
  ext p
  constructor
  · intro hp
    exact imageSet_subset H _ hp
  · intro hp
    exact mem_map.mpr ⟨⟨p,hp⟩, mem_univ _,rfl⟩

theorem imageSet_insert (p : P H) (T : Finset (P H)) :
    imageSet H (insert p T) = insert p.val (imageSet H T) := by simp [imageSet,toNat]

theorem weightRank_eq (F : Finset (Finset (P H))) :
    (∑ T ∈ F, ∏ p ∈ T, n H p) = Boundary.rank (imageFamily H F) := by
  rw [Boundary.rank,imageFamily,sum_image (fun x _ y _ h => imageSet_injective H h)]
  apply sum_congr rfl
  intro T _
  rw [imageSet,prod_map]
  rfl

def imageAway (p : P H) (S : Finset (BoundaryMatrix.Away p)) : Finset ℕ :=
  imageSet H (BoundaryMatrix.lift p S)

theorem imageAway_inj (p : P H) : Function.Injective (imageAway H p) := by
  intro S T h
  have he := imageSet_injective H h
  calc
    S = drop p (lift p S) := (drop_lift p S).symm
    _ = drop p (lift p T) := congrArg (drop p) he
    _ = T := drop_lift p T

theorem mem_imageAway (p : P H) (S : Finset (BoundaryMatrix.Away p)) (q : ℕ) :
    q ∈ imageAway H p S ↔ ∃ x ∈ S, (x.1.val : ℕ) = q := by
  simp [imageAway,imageSet,lift,Finset.map_map,toNat]

theorem imageAway_subset (p : P H) (S : Finset (BoundaryMatrix.Away p)) :
    imageAway H p S ⊆ H.erase p.val := by
  intro q hq
  obtain ⟨x,_,rfl⟩ := (mem_imageAway H p S q).mp hq
  exact mem_erase.mpr ⟨fun he => x.property (Subtype.ext he),x.1.property⟩

theorem imageAway_surj (p : P H) {T : Finset ℕ} (hT : T ⊆ H.erase p.val) :
    ∃ S : Finset (BoundaryMatrix.Away p), imageAway H p S = T := by
  let S : Finset (BoundaryMatrix.Away p) := univ.filter (fun x => x.1.val ∈ T)
  refine ⟨S,?_⟩
  ext q
  rw [mem_imageAway]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_filter.mp hx).2
  · intro hq
    obtain ⟨hne,hH⟩ := mem_erase.mp (hT hq)
    let x : BoundaryMatrix.Away p := ⟨⟨q,hH⟩,fun he => hne (congrArg Subtype.val he)⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩

theorem jump_read {F : Finset (Finset (P H))} (p : P H) (S : Finset (BoundaryMatrix.Away p)) :
    Boundary.jump (imageFamily H F) (imageAway H p S) p.val =
      if (lift p S ∈ F) ≠ (insert p (lift p S) ∈ F) then 1 else 0 := by
  rw [Boundary.jump,show imageAway H p S = imageSet H (lift p S) from rfl,← imageSet_insert H p]
  simp only [mem_image_iff H]
  by_cases h₀ : lift p S ∈ F <;> by_cases h₁ : insert p (lift p S) ∈ F <;> simp [h₀,h₁]

theorem local_weight (hH : ∀ p ∈ H, Nat.Prime p)
    (F : Finset (Finset (P H))) (p : P H) :
    ((∑ T ∈ (univ : Finset (BoundaryMatrix.Away p)).powerset.filter
       (fun T => (BoundaryMatrix.lift p T ∈ F) ≠ (insert p (BoundaryMatrix.lift p T) ∈ F)),
      ∏ q ∈ T, n H q : ℕ) : ℝ) =
      ∑ T ∈ (H.erase p.val).powerset, Boundary.weight T * Boundary.jump (imageFamily H F) T p.val := by
  rw [Nat.cast_sum,sum_filter]
  refine sum_bij (fun T _ => imageAway H p T) ?_ ?_ ?_ ?_
  · intro T _
    exact mem_powerset.mpr (imageAway_subset H p T)
  · intro a _ b _ h
    exact imageAway_inj H p h
  · intro T hT
    obtain ⟨S,hS⟩ := imageAway_surj H p (mem_powerset.mp hT)
    exact ⟨S,mem_powerset.mpr (subset_univ _),hS⟩
  · intro T _
    have Hwick : Boundary.weight (imageAway H p T) = ((∏ q ∈ T, n H q : ℕ):ℝ) := by
      rw [Boundary.weight,imageAway,imageSet,BoundaryMatrix.lift,prod_map,prod_map,Nat.cast_prod]
      apply prod_congr rfl
      intro q _
      rw [n,Nat.cast_sub (show 1 ≤ q.val.val from (hH _ q.val.property).one_lt.le),Nat.cast_one]
      rfl
    rw [jump_read H p,Hwick]
    split <;> simp

end
end Unity.BoundaryTransport
