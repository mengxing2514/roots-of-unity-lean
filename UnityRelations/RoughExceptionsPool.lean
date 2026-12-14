module

public import UnityRelations.RoughConnectedDefs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Finset.Prod

/-!
# Recovering exceptional roots from a fixed projection

An occurrence is specified by a projected root and one d-th root
of unity. The recursion for words includes a blank position, so
one bound covers all multiset lengths up to the cutoff.
-/

@[expose] public section
noncomputable section
namespace Unity.RoughExceptions
open Finset Unity.RoughConnected
open scoped Classical

variable {α : Type*}

/-- All multisets obtained by filling at most k positions. -/
def pool (A : Finset α) : ℕ → Finset (Multiset α)
  | 0 => {0}
  | k+1 => pool A k ∪ (A ×ˢ pool A k).image (fun p => p.1 ::ₘ p.2)

theorem pool_card (A : Finset α) (k : ℕ) : (pool A k).card ≤ (A.card + 1) ^ k := by
  induction k with
  | zero => simp [pool]
  | succ k ih =>
    rw [pool,pow_succ]
    refine (card_union_le _ _).trans ?_
    have him : ((A ×ˢ pool A k).image (fun p => p.1 ::ₘ p.2)).card ≤
        A.card * (pool A k).card := card_image_le.trans_eq (card_product _ _)
    calc
      _ ≤ (pool A k).card + A.card * (pool A k).card := Nat.add_le_add_left him _
      _ = (pool A k).card * (A.card+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm A.card,
          Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem mem_pool {A : Finset α} {k : ℕ} {E : Multiset α} (hk : E.card ≤ k)
    (ha : ∀ z ∈ E, z ∈ A) : E ∈ pool A k := by
  induction k generalizing E with
  | zero =>
    have he : E = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [he,pool]
  | succ k ih =>
    rw [pool,Finset.mem_union]
    by_cases hz : E = 0
    · subst E
      exact Or.inl (ih (by simp) ha)
    · obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hz
      obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hx
      rw [Multiset.card_cons] at hk
      have ht := ih (Nat.le_of_succ_le_succ hk)
        (fun z h => ha z (Multiset.mem_cons_of_mem h))
      exact Or.inr (mem_image.mpr ⟨(x,T), mem_product.mpr
        ⟨ha x (Multiset.mem_cons_self ..),ht⟩,rfl⟩)

/-- The possible roots are contained in a set of size at most N d. -/
theorem alphabet {N n d : ℕ} {S₀ : Finset ℂ} (hd : 0 < d) (hc : n.Coprime d)
    (hs : S₀.card ≤ N) :
    ∃ A : Finset ℂ, A.card ≤ N*d ∧ ∀ z : ℂ, z^(n*d) = 1 → proj n d z ∈ S₀ → z ∈ A := by
  let D := Polynomial.nthRootsFinset d (1 : ℂ)
  have hD : D.card = d := (Complex.isPrimitiveRoot_exp d hd.ne').card_nthRootsFinset
  refine ⟨(S₀ ×ˢ D).image (fun p => p.1 * p.2),card_image_le.trans ?_,?_⟩
  · rw [card_product,hD]
    exact Nat.mul_le_mul_right _ hs
  · intro z hz hproj
    exact mem_image.mpr ⟨(proj n d z,proj d n z),mem_product.mpr ⟨hproj,
      (Polynomial.mem_nthRootsFinset hd (1 : ℂ)).mpr (proj_pow_right hc hz)⟩,
      proj_mul_proj hc hz⟩

theorem count_nat {N n d k : ℕ} {S₀ : Finset ℂ} {F : Finset (Multiset ℂ)}
    (hd : 0 < d) (hc : n.Coprime d) (hs : S₀.card ≤ N)
    (hf : ∀ E ∈ F, E.card ≤ k ∧ ∀ z ∈ E, z^(n*d) = 1 ∧ proj n d z ∈ S₀) :
    F.card ≤ (N*d+1)^k := by
  obtain ⟨A,hA,ha⟩ := alphabet hd hc hs
  have hsub : F ⊆ pool A k := by
    intro E hE
    obtain ⟨hlen,hz⟩ := hf E hE
    exact mem_pool hlen (fun z h => ha z (hz z h).1 (hz z h).2)
  exact (card_le_card hsub).trans ((pool_card A k).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hA _) _))

end Unity.RoughExceptions
end
