module

public import UnityRelations.MiddleRoutesDefs

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

variable {p m d : ℕ} {u : Fin p → ℂ} {L : Row}

@[simp] theorem projected_card (m d : ℕ) (L : Row) : (projected m d L).card = L.card :=
  Multiset.card_map _ _

@[simp] theorem projected_add (m d : ℕ) (L K : Row) :
    projected m d (L + K) = projected m d L + projected m d K := by simp [projected]

@[simp] theorem projected_child (m d : ℕ) (L K : Row) :
    projected m d (child L K) = projected m d L + projected m d K := by
  rw [child,projected_add]
  simp only [projected,Multiset.map_map]
  rfl

theorem projected_sum {ι : Type} (m d : ℕ) (I : Finset ι) (f : ι → Row) :
    projected m d (∑ i ∈ I, f i) = ∑ i ∈ I, projected m d (f i) := by
  let F : Row →+ Multiset ℂ := ⟨⟨projected m d, by simp [projected]⟩, projected_add m d⟩
  exact map_sum F _ _

theorem bucket_mono {M M' : Multiset ℂ} (h : M ≤ M') (m : ℕ) (u : Fin p → ℂ) (i : Fin p) :
    bucket m u M i ≤ bucket m u M' i := Multiset.map_le_map (Multiset.filter_le_filter _ h)

theorem bucket_projected (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (hL : ∀ x ∈ L, x.1 ^ (p*m*d) = 1) (u : Fin p → ℂ) (i : Fin p) :
    bucket m u (projected (p*m) d L) i = projected m d (rows m d u L i) := by
  induction L using Multiset.induction_on with
  | empty => simp [bucket,projected,rows]
  | cons x L ih =>
    have hx := hL x (Multiset.mem_cons_self ..)
    have he := ih (fun y hy => hL y (Multiset.mem_cons_of_mem hy))
    rw [rows_cons, projected_add, ← he]
    by_cases h : proj p (m*d) x.1 = u i <;>
      simp [bucket,projected,digit_proj hc hd hx,rest_proj hc hd hx,h,Multiset.singleton_add]

theorem fits (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (hL : ∀ x ∈ L, x.1 ^ (p*m*d) = 1) {M : Multiset ℂ}
    (h : projected (p*m) d L ≤ M) (u : Fin p → ℂ) (i : Fin p) :
    projected m d (rows m d u L i) ≤ bucket m u M i := by
  rw [← bucket_projected hc hd hL]
  exact bucket_mono h m u i

end Unity.MiddleRoutes
end
