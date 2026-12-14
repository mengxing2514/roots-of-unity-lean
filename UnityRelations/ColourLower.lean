module

public import UnityRelations.PrimeCycle
public import UnityRelations.ColourLowerLimit

@[expose] public section

/-! The sharp lower bound for Theorem 1.3. The only hypothesis on a proposed
bound q is that q bounds all finite fractional ratios; an upper-colouring
construction is not needed to test that bound. -/

namespace Unity.ColourLower

open Finset Real CyclotomicBox Colouring13
open scoped Classical BigOperators
noncomputable section

section Pack

variable {P : Type*} [Fintype P] [DecidableEq P]
  (n : P → ℕ) (hco : ∀ p q, p ≠ q → (n p + 1).Coprime (n q + 1))

def finiteRoots : Finset Root := univ.map (PrimeCycle.embed n hco)

theorem finiteRoots_card : (finiteRoots n hco).card = Fintype.card (Digits n) := by
  simp [finiteRoots]

private def coefficient {H : ℕ} {T : Finset Root} (a : T → Fin (H + 1)) (z : Root) : ℤ :=
  if hz : z ∈ T then (a ⟨z, hz⟩).val else 0

private theorem coefficient_bounds {H : ℕ} {T : Finset Root} (a : T → Fin (H + 1)) (z : Root) :
    0 ≤ coefficient a z ∧ coefficient a z ≤ H := by
  unfold coefficient
  split <;> omega

private def source {H : ℕ} {T : Finset Root} (a : T → Fin (H + 1)) (t : Digits n) : ℤ :=
  coefficient a (PrimeCycle.root n t)

private theorem source_total {H : ℕ} {T : Finset Root} (a : T → Fin (H + 1))
    (hT : T ⊆ finiteRoots n hco) :
    PrimeCycle.total n (source n a) = ∑ z ∈ T, (coefficient a z : ℂ) * (z : ℂ) := by
  unfold PrimeCycle.total
  have hs : (∑ z ∈ finiteRoots n hco, (coefficient a z : ℂ) * (z : ℂ)) =
      ∑ t : Digits n, (source n a t : ℂ) * PrimeCycle.value n t := by
    rw [finiteRoots, sum_map]
    rfl
  rw [← hs]
  symm
  apply sum_subset hT
  intro z _ hz
  simp [coefficient, hz]

private theorem source_inj {H : ℕ} {T : Finset Root} (hT : T ⊆ finiteRoots n hco)
    (hind : Independent H (↑T : Set Root)) (hn : ∀ p, 0 < n p) :
    Function.Injective (fun a : T → Fin (H + 1) => canonical n (source n a)) := by
  intro a b h
  change canonical n (source n a) = canonical n (source n b) at h
  have he : PrimeCycle.total n (source n a) = PrimeCycle.total n (source n b) := by
    rw [PrimeCycle.total_expand n hn, PrimeCycle.total_expand n hn, h]
  rw [source_total n hco a hT, source_total n hco b hT] at he
  let d (z : Root) := coefficient a z - coefficient b z
  have hd (z : Root) : |d z| ≤ (H : ℤ) := by
    obtain ⟨ha₀, ha₁⟩ := coefficient_bounds a z
    obtain ⟨hb₀, hb₁⟩ := coefficient_bounds b z
    unfold d
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hz : ∑ z ∈ T, (d z : ℂ) * (z : ℂ) = 0 := by
    simp only [d, Int.cast_sub, sub_mul, sum_sub_distrib, he, sub_self]
  have hzero := hind T (Set.Subset.refl _) d (fun z _ => hd z) hz
  funext z
  apply Fin.ext
  have ht := hzero z z.property
  simp only [d, coefficient, dite_eq_left z.property] at ht
  exact_mod_cast (sub_eq_zero.mp ht)

theorem finiteRoots_packing (hn : ∀ p, 0 < n p) {k H : ℕ}
    (hk : 0 < k) (hd : Fintype.card (BasisDigits n) = 2 * k)
    (T : Finset Root) (hT : T ⊆ finiteRoots n hco)
    (hind : Independent H (↑T : Set Root)) :
    2 * (T.card : ℝ) * log ((H : ℝ) + 1) ≤
      (Fintype.card (BasisDigits n) : ℝ) *
        ((∑ p, log ((n p : ℝ) + 1) / (n p : ℝ)) +
          log (packingConstant H *
            ((Fintype.card (Digits n) : ℝ) / Fintype.card (BasisDigits n)))) := by
  let : Nonempty (T → Fin (H + 1)) := ⟨fun _ => 0⟩
  have h := card_packing n hn hk hd (source n (H := H) (T := T))
    (fun a t => by
      have hb := coefficient_bounds a (PrimeCycle.root n t)
      exact abs_of_nonneg hb.1 ▸ hb.2) (source_inj n hco hT hind hn)
  simpa only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ,
    Fintype.card_coe, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    log_pow, mul_assoc] using h

end Pack

private abbrev P (r : ℕ) := (↑(Boundary.primesTo r) : Type)
private def pred (r : ℕ) (p : P r) : ℕ := p.val - 1

private theorem isPrime (r : ℕ) (p : P r) : p.val.Prime :=
  (Boundary.mem_primesTo.mp p.property).2

private theorem pred_pos (r : ℕ) (p : P r) : 0 < pred r p := by
  have := (isPrime r p).two_le
  unfold pred
  omega

private theorem pred_add_one (r : ℕ) (p : P r) : pred r p + 1 = p.val := by
  have := (isPrime r p).two_le
  unfold pred
  omega

private theorem coprime (r : ℕ) (p q : P r) (h : p ≠ q) :
    (pred r p + 1).Coprime (pred r q + 1) := by
  rw [pred_add_one, pred_add_one]
  exact (isPrime r p).coprime_iff_not_dvd.mpr fun hv =>
    h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (isPrime r p) (isPrime r q)).mp hv))

private def prefixSet (r : ℕ) : Finset Root := finiteRoots (pred r) (coprime r)

private theorem prefix_card (r : ℕ) :
    (prefixSet r).card = Fintype.card (Digits (pred r)) := finiteRoots_card _ _

private theorem prefix_dimensions {r : ℕ} (hr : 3 ≤ r) :
    ∃ k : ℕ, 0 < k ∧ Fintype.card (BasisDigits (pred r)) = 2 * k := by
  let p₃ : P r := ⟨3, Boundary.mem_primesTo.mpr ⟨hr, Nat.prime_three⟩⟩
  refine ⟨∏ p ∈ (univ : Finset (P r)).erase p₃, pred r p,
    prod_pos (fun p _ => pred_pos r p), ?_⟩
  simp only [BasisDigits, Fintype.card_pi, Fintype.card_fin]
  rw [← mul_prod_erase univ (pred r) (mem_univ p₃)]
  rfl

private theorem dim_pos (r : ℕ) : 0 < Fintype.card (BasisDigits (pred r)) := by
  simp only [BasisDigits, Fintype.card_pi, Fintype.card_fin]
  exact prod_pos fun p _ => pred_pos r p

private theorem dim_ratio (r : ℕ) :
    (Fintype.card (Digits (pred r)) : ℝ) / Fintype.card (BasisDigits (pred r)) =
      ColourLowerLimit.G r := by
  simp only [Digits, BasisDigits, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  rw [← prod_div_distrib]
  unfold ColourLowerLimit.G Boundary.euler
  rw [← Finset.prod_coe_sort (Boundary.primesTo r)]
  change (∏ p : P r, (((pred r p + 1 : ℕ) : ℝ) / pred r p)) = _
  apply prod_congr rfl
  intro p _
  rw [pred_add_one, pred, Nat.cast_sub ((isPrime r p).one_lt.le), Nat.cast_one]
  have h := Boundary.factor_pos (isPrime r p)
  have hp : (0 : ℝ) < p.val := by linarith
  field_simp

private theorem dim_weight (r : ℕ) :
    (∑ p : P r, log ((pred r p : ℝ) + 1) / (pred r p : ℝ)) = ColourLowerLimit.W r := by
  unfold ColourLowerLimit.W
  rw [← Finset.sum_coe_sort (Boundary.primesTo r)]
  apply sum_congr rfl
  intro p _
  simp [pred, Nat.cast_sub ((isPrime r p).one_lt.le)]

/-- Sharp lower bound on every proposed upper bound for the finite
fractional ratios. In particular this makes no assumption that a
finite palette has already been constructed. -/
theorem sharp_lower_majorant (H : ℕ) {q : ℝ} (hq : ∀ x ∈ ratios H, x ≤ q) :
    2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1) ≤ q := by
  apply ColourLowerLimit.sharp_constant (packingConstant_pos H)
  intro r hr
  obtain ⟨k, hk, hd⟩ := prefix_dimensions hr
  let S := prefixSet r
  have hS : S.Nonempty := ⟨PrimeCycle.embed (pred r) (coprime r) (fun _ => 0), by
    unfold S prefixSet finiteRoots
    exact mem_map.mpr ⟨fun _ => 0, mem_univ _, rfl⟩⟩
  let Is := S.powerset.filter (fun T : Finset Root => Independent H (↑T : Set Root))
  have hIs : Is.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro U hU c hc he x hx
    exact (Finset.notMem_empty x (hU hx)).elim
  obtain ⟨T, hT, ha⟩ := Finset.exists_mem_eq_sup Is hIs Finset.card
  have hT' := mem_filter.mp hT
  have hpack := finiteRoots_packing (pred r) (coprime r) (pred_pos r) hk hd
    T (mem_powerset.mp hT'.1) hT'.2
  rw [dim_weight r, dim_ratio r] at hpack
  have ha' : alpha H S = T.card := ha
  have hb : (0 : ℝ) < T.card := by
    exact_mod_cast (ha' ▸ alpha_pos H hS)
  have hq' : (S.card : ℝ) ≤ q * (T.card : ℝ) := by
    apply (div_le_iff₀ hb).mp
    rw [← ha']
    exact hq _ ⟨S, hS, rfl⟩
  have hdpos : (0 : ℝ) < Fintype.card (BasisDigits (pred r)) := by exact_mod_cast dim_pos r
  have hmult : 2 * (S.card : ℝ) * log ((H : ℝ) + 1) ≤
      q * ((Fintype.card (BasisDigits (pred r)) : ℝ) *
        (ColourLowerLimit.W r + log (packingConstant H * ColourLowerLimit.G r))) := by
    have hq₀ : (0 : ℝ) ≤ q := by
      exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        (hq _ ⟨S, hS, rfl⟩)
    calc
      _ ≤ 2 * (q * (T.card : ℝ)) * log ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num))
          (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg H)))
      _ = q * (2 * (T.card : ℝ) * log ((H : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpack hq₀
  rw [show S.card = _ from prefix_card r] at hmult
  have hf := div_le_div_of_nonneg_right hmult hdpos.le
  calc
    _ = (2 * (Fintype.card (Digits (pred r)) : ℝ) * log ((H : ℝ) + 1)) /
          Fintype.card (BasisDigits (pred r)) := by rw [← dim_ratio r]; ring
    _ ≤ _ := hf
    _ = _ := by field_simp

/-- The sharp bound on the real-valued fractional number whenever the
ratios are bounded above. This is implied by any finite colouring. -/
theorem sharp_fractional_lower (H : ℕ) (hb : BddAbove (ratios H)) :
    2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1) ≤ fractional H :=
  sharp_lower_majorant H fun _ hx => le_csSup hb hx


/-- Extended-real fractional colouring number, meaningful even before a
finite colouring has been established. -/
def fractionalExtended (H : ℕ) : ENNReal :=
  sSup (ENNReal.ofReal '' ratios H)

theorem sharp_fractional_lower_unconditional (H : ℕ) :
    ENNReal.ofReal (2 * exp eulerMascheroniConstant * log ((H : ℝ) + 1)) ≤
      fractionalExtended H := by
  by_cases ht : fractionalExtended H = ⊤
  · simp [ht]
  · rw [← ENNReal.ofReal_toReal ht]
    apply ENNReal.ofReal_le_ofReal
    apply sharp_lower_majorant
    intro x hx
    have hp : 0 ≤ x := by
      obtain ⟨S, hs, rfl⟩ := hx
      positivity
    have hh : ENNReal.ofReal x ≤ fractionalExtended H :=
      le_sSup ⟨x, hx, rfl⟩
    exact (ENNReal.toReal_ofReal hp) ▸ ENNReal.toReal_mono ht hh

end
end Unity.ColourLower
