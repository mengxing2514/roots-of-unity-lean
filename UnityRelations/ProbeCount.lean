module

public import UnityRelations.ProbeCountTree

/-!
# The partial recovery bound

For each object, multiply over its own trials, with repetitions of records
permitted. Each coordinate of the path contributes at least once after
raising to the recovery exponent. A double count over the *distinct*
records then gives the cardinality bound.
-/

@[expose] public section

noncomputable section

namespace Unity.ProbeCount
open Finset
open scoped Classical

variable {α β γ τ ι : Type*} [Fintype ι] [LinearOrder ι]

private def Compatible (trials : α → Finset τ) (record : α → τ → γ) (t : γ) (x : α) : Prop :=
  ∃ u ∈ trials x, record x u = t

private def weight (s : Finset α) (value : α → ι → β)
    (trials : α → Finset τ) (record : α → τ → γ) (x : α) (t : γ) : ℚ :=
  ∏ i, factor s value (Compatible trials record t) x i

variable {s : Finset α} {value : α → ι → β} {x : α} {q : ℕ}
    {trials : α → Finset τ} {record : α → τ → γ}

private theorem weight_nonneg (hx : x ∈ s) (t : γ) :
    0 ≤ weight s value trials record x t :=
  prod_nonneg fun i _ => zero_le_one.trans (one_le_factor hx value _ i)

private theorem recovered (hinj : Set.InjOn value ↑s) (hx : x ∈ s)
    (hf : ∀ i, (trials x).card ≤
      q * ((trials x).filter fun u => Forced s value trials record x u i).card) :
    (s.card : ℚ) ^ (trials x).card ≤
      (∏ u ∈ trials x, weight s value trials record x (record x u)) ^ q := by
  have hfactor (u : τ) (i : ι) :
      factor s value (Compatible trials record (record x u)) x i =
        if Forced s value trials record x u i then ratio s value x i else 1 := by
    have he : Decided s value (Compatible trials record (record x u)) x i ↔
        Forced s value trials record x u i := by
      constructor
      · exact fun h y hy v hv he => h y hy ⟨v,hv,he⟩
      · rintro h y hy ⟨v,hv,he⟩
        exact h y hy v hv he
    exact if_congr he rfl rfl
  unfold weight
  rw [← path hinj hx,← prod_pow,prod_comm,← prod_pow]
  refine prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (one_le_ratio hx value i)) _) ?_
  intro i _
  simp_rw [hfactor]
  rw [← prod_filter,prod_const,← pow_mul,mul_comm _ q]
  exact pow_le_pow_right₀ (one_le_ratio hx value i) (hf i)

private theorem large_record (hinj : Set.InjOn value ↑s) (hx : x ∈ s)
    (hne : (trials x).Nonempty)
    (hf : ∀ i, (trials x).card ≤
      q * ((trials x).filter fun u => Forced s value trials record x u i).card)
    {L : ℕ} (hl : L ^ q < s.card) :
    ∃ u ∈ trials x, (L : ℚ) < weight s value trials record x (record x u) := by
  by_contra! hsmall
  have hc : (L : ℚ)^q < s.card := by exact_mod_cast hl
  have hp := pow_lt_pow_left₀ hc (by positivity) (card_pos.mpr hne).ne'
  refine hp.not_ge ((recovered hinj hx hf).trans ?_)
  calc
    _ ≤ (∏ _ ∈ trials x, (L : ℚ)) ^ q :=
      pow_le_pow_left₀ (prod_nonneg fun _ _ => weight_nonneg hx _)
        (prod_le_prod₀ (fun _ _ => weight_nonneg hx _) hsmall) q
    _ = ((L : ℚ)^q) ^ (trials x).card := by
      rw [prod_const,← pow_mul,mul_comm,pow_mul]

/-- If each coordinate is forced on at least one trial in every `q`,
then the population is at most the `q`-th power of the number of records.
The trial sets may depend on the object. -/
theorem count (s : Finset α) (value : α → ι → β) (T : Finset γ)
    (trials : α → Finset τ) (record : α → τ → γ) (q : ℕ) (_hq : 0 < q)
    (hinj : Set.InjOn value ↑s) (hT : ∀ x ∈ s, ∀ u ∈ trials x, record x u ∈ T)
    (hne : ∀ x ∈ s, (trials x).Nonempty)
    (hforce : ∀ x ∈ s, ∀ i, (trials x).card ≤
      q * ((trials x).filter fun u => Forced s value trials record x u i).card) :
    s.card ≤ T.card ^ q := by
  by_contra! h
  let R := Compatible trials record
  let w := weight s value trials record
  have hlarge (x : α) (hx : x ∈ s) :
      (T.card : ℚ) < ∑ t ∈ T.filter (fun t => R t x), w x t := by
    obtain ⟨u,hu,hlt⟩ := large_record hinj hx (hne x hx) (hforce x hx) h
    exact hlt.trans_le (single_le_sum (f := w x) (fun t _ => weight_nonneg hx t)
      (mem_filter.mpr ⟨hT x hx u hu,⟨u,hu,rfl⟩⟩))
  have hs : s.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  have hlt := sum_lt_sum_of_nonempty hs hlarge
  refine hlt.not_ge ?_
  calc
    _ = ∑ t ∈ T, ∑ x ∈ s.filter (R t), w x t := by
      simp_rw [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ T, (s.card : ℚ) := sum_le_sum fun t _ => mass s value (R t)
    _ = ∑ _ ∈ s, (T.card : ℚ) := by simp only [sum_const,nsmul_eq_mul,mul_comm]

end Unity.ProbeCount
end
