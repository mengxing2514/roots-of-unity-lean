module

public import UnityRelations.LeafGeometryDefs
public import UnityRelations.CyclotomicRank
public import UnityRelations.BoundaryTransport

/-! # Coordinate systems for squarefree high and low orders -/

@[expose] public section
noncomputable section
namespace Unity.LeafGeometry
open Finset CyclotomicSlice CyclotomicBox
open scoped Classical

abbrev axes (d : ℕ) := BoundaryTransport.n d.primeFactors
abbrev Coord (d : ℕ) := Digits (axes d)

variable {n d : ℕ}

theorem axis_eq (p : ↥d.primeFactors) : axes d p + 1 = p.val :=
  Nat.sub_add_cancel (Nat.prime_of_mem_primeFactors p.property).one_lt.le

theorem axes_prime (p : ↥d.primeFactors) : (axes d p + 1).Prime := by
  rw [axis_eq]
  exact Nat.prime_of_mem_primeFactors p.property

theorem axes_coprime (p q : ↥d.primeFactors) (h : p ≠ q) :
    (axes d p + 1).Coprime (axes d q + 1) :=
  (Nat.coprime_primes (axes_prime p) (axes_prime q)).mpr (by
    rw [axis_eq,axis_eq]; exact fun e => h (Subtype.ext e))

theorem both_prime (p : ↥d.primeFactors ⊕ ↥n.primeFactors) :
    (Sum.elim (axes d) (axes n) p + 1).Prime := by
  cases p with
  | inl p => exact axes_prime p
  | inr p => exact axes_prime p

theorem both_coprime (hc : n.Coprime d)
    (p q : ↥d.primeFactors ⊕ ↥n.primeFactors) (h : p ≠ q) :
    (Sum.elim (axes d) (axes n) p + 1).Coprime (Sum.elim (axes d) (axes n) q + 1) := by
  rcases p with p|p <;> rcases q with q|q
  · exact axes_coprime p q (fun e => h (congrArg Sum.inl e))
  · change (axes d p + 1).Coprime (axes n q + 1)
    rw [axis_eq,axis_eq]
    exact hc.symm.of_dvd (Nat.dvd_of_mem_primeFactors p.property)
      (Nat.dvd_of_mem_primeFactors q.property)
  · change (axes n p + 1).Coprime (axes d q + 1)
    rw [axis_eq,axis_eq]
    exact hc.of_dvd (Nat.dvd_of_mem_primeFactors p.property)
      (Nat.dvd_of_mem_primeFactors q.property)
  · exact axes_coprime p q (fun e => h (congrArg Sum.inr e))

theorem order_axes (hd : Squarefree d) : CyclotomicRank.order (axes d) = d := by
  unfold CyclotomicRank.order
  simp only [axis_eq]
  exact (Finset.prod_subtype d.primeFactors (fun _ => Iff.rfl) id).symm.trans
    (Nat.prod_primeFactors_of_squarefree hd)

theorem card_coord (hd : Squarefree d) : Fintype.card (Coord d) = d :=
  (CyclotomicRank.order_eq_card (axes d)).symm.trans (order_axes hd)

def rootsEquiv (hd : Squarefree d) : Coord d ≃ R d :=
  Equiv.ofBijective (fun x => ⟨PrimeCycle.value (axes d) x, by
      convert CyclotomicRank.value_order (axes d) x using 1
      rw [order_axes hd]⟩)
    ⟨fun _ _ h => PrimeCycle.value_injective _ axes_coprime (congrArg Subtype.val h), by
      intro z
      obtain ⟨x,hx⟩ := CyclotomicRank.value_surj_on (axes d) axes_coprime
        (z := z.val) (by rw [order_axes hd,z.property])
      exact ⟨x,Subtype.ext hx⟩⟩

theorem rootsEquiv_apply (hd : Squarefree d) (x : Coord d) :
    (rootsEquiv hd x : ℂ) = PrimeCycle.value (axes d) x := rfl

theorem encode_high {ι : Type} (hn : Squarefree n) (g : ι → ℂ)
    (hgi : Function.Injective g) (hg : ∀ i, (g i)^n = 1) :
    ∃ e : ι ↪ Coord n, ∀ i, PrimeCycle.value (axes n) (e i) = g i := by
  let e (i : ι) := (rootsEquiv hn).symm ⟨g i,hg i⟩
  have he (i) : PrimeCycle.value (axes n) (e i) = g i :=
    congrArg Subtype.val ((rootsEquiv hn).apply_symm_apply ⟨g i,hg i⟩)
  exact ⟨⟨e,fun i j h => hgi ((he i).symm.trans
    ((congrArg (PrimeCycle.value (axes n)) h).trans (he j)))⟩,he⟩

end Unity.LeafGeometry
end
