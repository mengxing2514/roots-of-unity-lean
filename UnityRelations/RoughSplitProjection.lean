module

public import UnityRelations.RoughSplitDefs
public import UnityRelations.RoughConnected
public import UnityRelations.PrimeProductsBasic

/-!
# Exact prime support is preserved by coprime projection
-/

@[expose] public section
noncomputable section
namespace Unity.RoughSplit
open Finset Unity.RoughConnected
open scoped Classical

variable {P Q : Finset ℕ} {S : Finset ℂ}

theorem modulus_pos (hp : ∀ p ∈ P, p.Prime) : 0 < modulus P :=
  PrimeProducts.prime_prod_pos hp

theorem modulus_squarefree (hp : ∀ p ∈ P, p.Prime) : Squarefree (modulus P) :=
  PrimeProducts.prime_prod_squarefree hp

theorem modulus_union (hd : Disjoint P Q) :
    modulus (P ∪ Q) = modulus P * modulus Q := Finset.prod_union hd

theorem modulus_coprime (hp : ∀ p ∈ P ∪ Q, p.Prime) (hd : Disjoint P Q) :
    (modulus P).Coprime (modulus Q) := by
  have h := modulus_squarefree hp
  rw [modulus_union hd] at h
  exact Nat.coprime_of_squarefree_mul h

theorem Valid.prime_left (h : Valid (P ∪ Q) S) : ∀ p ∈ P, p.Prime :=
  fun p hp => h.prime p (mem_union_left _ hp)

theorem Valid.prime_right (h : Valid (P ∪ Q) S) : ∀ p ∈ Q, p.Prime :=
  fun p hp => h.prime p (mem_union_right _ hp)

theorem Valid.root_mul (h : Valid (P ∪ Q) S) (hd : Disjoint P Q) :
    ∀ z ∈ S, z ^ (modulus P * modulus Q) = 1 := by
  rw [← modulus_union hd]
  exact h.root

theorem Valid.left (h : Valid (P ∪ Q) S) (hd : Disjoint P Q) :
    Valid P (RoughSplit.left P Q S) := by
  have hc := modulus_coprime h.prime hd
  have hn := modulus_pos h.prime_left
  have hq := modulus_pos h.prime_right
  have hr := h.root_mul hd
  refine ⟨h.prime_left, ?_, Connected.image_proj hn hq hc hr h.connected, ?_, ?_⟩
  · exact mem_image.mpr ⟨1,h.one,proj_one _ _⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact proj_pow hc (hr x hx)
  · intro p hp
    obtain ⟨x,hx,hfull⟩ := h.used p (mem_union_left _ hp)
    refine ⟨proj (modulus P) (modulus Q) x, mem_image_of_mem _ hx, fun hx' => ?_⟩
    have hdiv : p ∣ modulus P := Finset.dvd_prod_of_mem (fun i => i) hp
    have he : modulus (P ∪ Q) / p = modulus Q * (modulus P / p) := by
      rw [modulus_union hd,Nat.mul_comm,Nat.mul_div_assoc _ hdiv]
    have h₂ := proj_pow_right hc (hr x hx)
    apply hfull
    rw [he,← proj_mul_proj hc (hr x hx),mul_pow,pow_mul',hx',one_pow,
      pow_mul,h₂,one_pow,mul_one]

theorem Valid.right (h : Valid (P ∪ Q) S) (hd : Disjoint P Q) :
    Valid Q (RoughSplit.right P Q S) :=
  Valid.left (show Valid (Q ∪ P) S by rw [Finset.union_comm]; exact h) hd.symm

/-- A pair of projected roots determines the original root. -/
theorem Valid.recover (h : Valid (P ∪ Q) S) (hd : Disjoint P Q)
    {z : ℂ} (hz : z ∈ S) :
    proj (modulus P) (modulus Q) z * proj (modulus Q) (modulus P) z = z :=
  proj_mul_proj (modulus_coprime h.prime hd) (h.root_mul hd z hz)

/-- Both projected ranks together are bounded by the size of the parent.
This is used at each internal vertex of the recursion. -/
theorem Valid.rank_sum (h : Valid (P ∪ Q) S) (hd : Disjoint P Q)
    (hne : (P ∪ Q).Nonempty) :
    rank (RoughSplit.left P Q S) + rank (RoughSplit.right P Q S) ≤ S.card :=
  rankbudget (modulus_pos h.prime_left) (modulus_pos h.prime_right)
    (modulus_coprime h.prime hd) (h.root_mul hd) h.connected (h.card_two hne)

end Unity.RoughSplit
end
