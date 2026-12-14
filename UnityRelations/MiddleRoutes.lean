module

public import UnityRelations.MiddleRoutesSend
public import UnityRelations.MiddleRoutesCode

@[expose] public section

noncomputable section
namespace Unity.MiddleRoutes

open Finset Unity.RoughConnected Unity.MiddleScan Unity.MiddleAxis
open scoped Classical

open Real

variable {α τ : Type} [Fintype τ] {p m d : ℕ} [NeZero p] {u : Fin p → ℂ}
  {E : τ → Multiset ℂ} {s : Finset α}

/-- An assignment of all nominal slots for one sample. -/
theorem pack (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (L : τ → Row) (S : ∀ t, Scan u (rows m d u (L t)))
    (hL : ∀ t, ∀ z ∈ L t, z.1 ^ (p*m*d) = 1)
    (hfit : ∀ t, projected (p*m) d (L t) ≤ E t) :
    ∃ f : Code m u E,
      (∀ j t, projected m d (child ((S t).A j) ((S t).B j)) ≤ targets m u E f j t) ∧
      charge m u E f ≤ 2 * ((N m E u 0 : ℝ) + ∑ t, (retiredSize (S t).T : ℝ)) := by
  choose f hcov hf using fun t => send (S t) (fits hc hd (hL t) (hfit t) u)
  refine ⟨f,fun j t => hcov t j, (sum_le_sum (fun t _ => hf t)).trans ?_⟩
  rw [← Finset.mul_sum, sum_add_distrib, ← Nat.cast_sum, bucket_N]

/-- One common choice of child slots for a large subfamily. Nominal slots
at index zero stay there, so the sizes add exactly, even for unused slots. -/
theorem route (hp : p.Prime) (hc : p.Coprime m) (hd : (p*m).Coprime d)
    (hu : ∀ i, u i ^ p = 1) (hi : Function.Injective u) (ho : Monotone (N m E u))
    (hE : ∀ t, ∀ x ∈ E t, x ^ (p*m) = 1)
    (hs : s.Nonempty) (L : α → τ → Row) (S : ∀ w t, Scan u (rows m d u (L w t)))
    (hL : ∀ w ∈ s, ∀ t, ∀ z ∈ L w t, z.1 ^ (p*m*d) = 1)
    (hfit : ∀ w ∈ s, ∀ t, projected (p*m) d (L w t) ≤ E t) :
    ∃ s' ⊆ s, s'.Nonempty ∧ ∃ E' : Fin p → τ → Multiset ℂ,
      (∀ j t, ∀ x ∈ E' j t, x ^ m = 1) ∧ (∑ j, mass (E' j)) = mass E ∧
      ∀ w ∈ s', (∀ j t, projected m d (child ((S w t).A j) ((S w t).B j)) ≤ E' j t) ∧
        log s.card ≤ log s'.card + 6 * ((mass E : ℝ) / p + ∑ t, (retiredSize (S w t).T : ℝ)) := by
  have ht := sum_N hp hc hu hi hE
  choose! f hcov hf using fun w hw => pack hc hd (L w) (S w) (hL w hw) (hfit w hw)
  obtain ⟨s',hsub,hn,ha⟩ := choose_exp s hs f (charge m u E) _ (partition_bound ho ht)
  obtain ⟨v,hv⟩ := hn
  refine ⟨s',hsub,⟨v,hv⟩,targets m u E (f v),target_pow hc hE _,
    target_mass hp hc hu hi hE _, fun w hw => ?_⟩
  obtain ⟨he,hl⟩ := ha w hw v hv
  refine ⟨fun j t => ?_,?_⟩
  · rw [he]
    exact hcov w (hsub hw) j t
  · have hr : (0:ℝ) ≤ ∑ t, (retiredSize (S w t).T : ℝ) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [mul_div_assoc] at hl
    linarith only [hl,zero_le ho ht,hf w (hsub hw),hr]

end Unity.MiddleRoutes
end
