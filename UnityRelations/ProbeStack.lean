module

public import UnityRelations.ProbeStackDepth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Two passes encoded in four bits per leaf

The increasing slots of one pass form a subset of the first 2s
integers. Read its elements in order to recover the stack depths.
The parent of i is the last earlier position of smaller depth.
Reversing the gap sequence gives the right endpoint in the same way.
-/
namespace Unity.ProbeStack
open Finset

abbrev Code := Finset ℕ × Finset ℕ

def bits (s : ℕ) (p : ℕ → ℕ) : Finset ℕ := (range s).image (slot s p)

def code (s : ℕ) (p : ℕ → ℕ) : Code := (bits s p,bits s (reverse s p))

def pool (s : ℕ) : Finset Code :=
  (range (2*s)).powerset ×ˢ (range (2*s)).powerset

theorem bits_card (s : ℕ) (p : ℕ → ℕ) : (bits s p).card = s := by
  rw [bits,card_image_of_injective _ (slot_strict s p).injective,card_range]

theorem bits_subset (s : ℕ) (p : ℕ → ℕ) : bits s p ⊆ range (2*s) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hi
  rw [mem_range,slot]
  omega

theorem mem_pool (s : ℕ) (p : ℕ → ℕ) : code s p ∈ pool s :=
  mem_product.mpr ⟨mem_powerset.mpr (bits_subset s p),
    mem_powerset.mpr (bits_subset s (reverse s p))⟩

theorem card_pool (s : ℕ) : (pool s).card = 16^s := by
  rw [pool,card_product,card_powerset,card_range,pow_mul,← mul_pow,
    show (2:ℕ)^2 * 2^2 = 16 by decide]

theorem card_code (s : ℕ) (W : Finset (ℕ → ℕ)) : (W.image (code s)).card ≤ 16^s := by
  rw [← card_pool]
  apply card_le_card
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact mem_pool s p

/-- Read the i-th slot and subtract it from twice the gap index. -/
def readDepth (b : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < b.card then 2*i - b.orderEmbOfFin rfl ⟨i,h⟩ else 0

def readLeft (b : Finset ℕ) (i : ℕ) : ℕ :=
  ((range i).filter fun j => readDepth b j < readDepth b i).sup id

def decode (s : ℕ) (c : Code) (i : ℕ) : ℕ × ℕ :=
  (readLeft c.1 i,s - readLeft c.2 (s-i))

variable {s i : ℕ} {p q : ℕ → ℕ}

theorem read_bits (p : ℕ → ℕ) (hi : i < s) :
    readDepth (bits s p) i = depth s p i := by
  have hc := bits_card s p
  have hi' : i < (bits s p).card := hi.trans_eq hc.symm
  let f : Fin (bits s p).card → ℕ := fun j => slot s p j.val
  have he : f = (bits s p).orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      exact mem_image_of_mem _ (mem_range.mpr (j.isLt.trans_eq hc))
    · exact fun _ _ h => slot_strict s p h
  rw [readDepth,dite_eq_left hi',← he]
  change 2*i - (2*i-depth s p i) = depth s p i
  have := depth_le s p i
  omega

theorem read_left (p : ℕ → ℕ) (hi : 1 ≤ i) (his : i < s) :
    readLeft (bits s p) i = left s p i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hji := mem_range.mp hj
    rw [read_bits p (hji.trans his),read_bits p his] at he
    exact le_of_not_gt fun h => he.not_ge (depth_between h hji.le)
  · have hlt := left_lt s p hi
    refine Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hlt,?_⟩)
    change readDepth (bits s p) (left s p i) < readDepth (bits s p) i
    rw [read_bits p (hlt.trans his),read_bits p his,depth_parent s p hi]
    exact Nat.lt_succ_self _

theorem decode_code (p : ℕ → ℕ) (hi : 1 ≤ i) (his : i < s) :
    decode s (code s p) i = (left s p i,right s p i) := by
  unfold decode code right
  dsimp only
  rw [read_left p hi his,read_left (reverse s p) (by omega) (by omega)]

theorem code_eq (h : code s p = code s q) {i : ℕ} (hi : 1 ≤ i) (his : i < s) :
    left s p i = left s q i ∧ right s p i = right s q i := by
  have he := decode_code p hi his
  rw [h,decode_code q hi his] at he
  exact Prod.mk.inj he.symm

/-- All actual pairs of endpoints, indexed by the s-1 gaps. -/
def endpoints (s : ℕ) (p : ℕ → ℕ) (j : Fin (s-1)) : ℕ × ℕ :=
  (left s p (j.val+1),right s p (j.val+1))

theorem endpoints_count (s : ℕ) :
    (Set.range (endpoints s)).Finite ∧ (Set.range (endpoints s)).ncard ≤ 16^s := by
  classical
  let f (c : Code) (j : Fin (s-1)) := decode s c (j.val+1)
  let A := (pool s).image f
  have hsub : Set.range (endpoints s) ⊆ (A : Set (Fin (s-1) → ℕ × ℕ)) := by
    rintro _ ⟨p,rfl⟩
    refine mem_image.mpr ⟨code s p,mem_pool s p,?_⟩
    funext j
    exact decode_code p (Nat.le_add_left 1 j.val) (by omega)
  refine ⟨A.finite_toSet.subset hsub,(Set.ncard_le_ncard hsub A.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans_eq (card_pool s)

end Unity.ProbeStack
