module

public import UnityRelations.WordDom
public import UnityRelations.WeightedField
public import UnityRelations.AxisEstimates
public import UnityRelations.InitialModel
public import UnityRelations.CyclotomicSlice

/-!
## Uniform domination on squarefree odd conductors

Take as initial lattice the integral span of the given labels. The recursive
embedding transports the bound from this lattice to an arbitrary product
of distinct odd primes. The cost of all successive normalizations is bounded
independently of the conductor, of the labels, and of their number.
-/

@[expose] public section
noncomputable section

namespace Unity.WeightedField

open Unity.Correlation Unity.MomentInduction Unity.CyclotomicSlice Unity.FieldAxes
open Unity.InitialModel
open scoped Classical

variable {ι : Type} [Fintype ι] [Nonempty ι] {D : IntermediateField ℚ ℂ}
    {a : ι → ℂ} {t : ℝ} {m : ℕ}

/-- At level one, the embedding is the inclusion of the label lattice. -/
def initialEmbedding (ha : ∀ i, a i ∈ D) (ht : 0 < t) (hu : t ≤ 1/8) :
    Embedding D 1 a (model a ht hu) where
  emb := InitialModel.emb a ht hu
  inj := emb_injective a ht hu
  ground := by
    intro x
    have hle : lattice a ≤ D.toSubfield.toAddSubgroup.toIntSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ha i
    exact le_K D 1 (hle (show (x : lattice a).val ∈ lattice a from x.property))
  covers := by
    intro s hs
    apply AddMonoidHom.mem_range.mp
    apply AddSubgroup.multiset_sum_mem
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
    have he : q.2 = 1 := by simpa using hs q hq
    rw [he, mul_one]
    exact label_mem_range a ht hu _

theorem initial_dom (ha : ∀ i, a i ∈ D) (ht : 0 < t) (hu : t ≤ 1/8) :
    Dom (initialEmbedding ha ht hu) (t / 2 / Fintype.card ι) :=
  fun _ _ hA => InitialModel.base a ht hu hA rfl

omit [Nonempty ι] in
/-- The word bound for a list of distinct fresh axes. No ordering on
the list is needed until the estimate for the retained parameter. -/
theorem dom_on_axes {M : Model} {e : Embedding D 1 a M} (ht : 0 < t)
    (he : Dom e (t / 2 / Fintype.card ι)) (hsq : Squarefree m) (hD : Fresh D m)
    (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hd : L.prod ∣ m) :
    ∃ j : Embedding D L.prod a (M.run L), Dom j (cut M.moments t L / Fintype.card ι) := by
  induction L with
  | nil => exact ⟨e, he⟩
  | cons p L ih =>
    obtain ⟨hprime, hL⟩ := List.forall_mem_cons.mp hp
    obtain _ | d := p
    · exact (Nat.not_prime_zero hprime).elim
    have hn : 0 < L.prod := List.prod_pos fun p h => (hL p h).pos
    rw [List.prod_cons, mul_comm] at hd ⊢
    obtain ⟨j, hj⟩ := ih hL ((Nat.dvd_mul_right ..).trans hd)
    have hnd := fresh_not_dvd hsq hprime hd
    have h0 : 0 ∉ L := fun h => Nat.not_prime_zero (hL _ h)
    have hpos : 0 ≤ cut M.moments t L / (Fintype.card ι : ℝ) :=
      div_nonneg (cut_pos _ ht _).le (Nat.cast_nonneg _)
    have step := hj.step hpos (slice hn hprime) hD hn hprime hd hnd
    rw [cut, M.moments_E h0 (Nat.succ_pos d), div_right_comm]
    exact ⟨_, step⟩

omit [Fintype ι] [Nonempty ι] in
theorem Dom.bound {M : Model} {e : Embedding D m a M} {r : ℝ} (h : Dom e r) :
    Bound m a r := by
  intro β A hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  obtain ⟨v, hv⟩ := e.covers s (hA s hs).1
  have he := hv.trans (hA s hs).2.1
  exact (h v A (by rw [he]; exact hA)).trans (M.normal.le_one v)

theorem odd_axes (hm : 0 < m) (ho : Odd m) (hsq : Squarefree m) :
    ∃ L : List ℕ, L.prod = m ∧ L.Pairwise (· ≥ ·) ∧ L.Nodup ∧
      ∀ p ∈ L, p.Prime ∧ 3 ≤ p := by
  refine ⟨m.primeFactorsList.reverse, ?_, ?_, ?_, ?_⟩
  · rw [List.prod_reverse, Nat.prod_primeFactorsList hm.ne']
  · exact List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted m).pairwise
  · exact List.nodup_reverse.mpr ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hsq)
  · intro p hp
    obtain ⟨hpr, hd⟩ := (Nat.mem_primeFactorsList hm.ne').mp (List.mem_reverse.mp hp)
    have hne : p ≠ 2 := by
      intro h
      subst p
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
    exact ⟨hpr, by have := hpr.two_le; omega⟩

/-- Unrestricted by the total length of the words being summed. -/
theorem word_bound {A : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (hu : t ≤ 1/8)
    (hm : 0 < m) (ho : Odd m) (hsq : Squarefree m) (hD : Fresh D m)
    (ha : ∀ i, a i ∈ D)
    (hest : Conclusion (model a ht hu).moments EntropyGain.theta A)
    (C : ℕ) (hC : (C : ℝ)⁻¹ ≤ t/2 * Real.exp (-1)) :
    Bound m a ((C : ℝ) * Fintype.card ι)⁻¹ := by
  obtain ⟨L, hprod, hsort, hn, hp⟩ := odd_axes hm ho hsq
  obtain ⟨j, hj⟩ := dom_on_axes ht (initial_dom ha ht hu) hsq hD L
    (fun p h => (hp p h).1) (dvd_of_eq hprod)
  have hcut := hC.trans (cut_lower ht hA hest hsort hn hp)
  rw [← hprod]
  refine (hj.mono (by positivity) ?_).bound
  rw [mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hcut (Nat.cast_nonneg _)

/-- The only dimension input here is the difference-set form of weak PFR.
The next module discharges it with the corresponding theorem of the PFR project. -/
theorem odd_model_of_dimension
    (hgg : ∀ (G : Type) [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G],
      EntropyGain.GGMT G) :
    ∃ C : ℕ, 0 < C ∧ OddModel C := by
  obtain ⟨A, t, hA, ht, hu, huni⟩ := Model.uniform
  have hr : 0 < t/2 * Real.exp (-1) := by positivity
  obtain ⟨C, hC⟩ := exists_nat_gt ((t/2 * Real.exp (-1))⁻¹)
  have hc : 0 < (C : ℝ) := (inv_pos.mpr hr).trans hC
  refine ⟨C, Nat.cast_pos.mp hc, ?_⟩
  intro D m hm ho hsq hD ι inst hι a ha _
  let M := model a ht hu
  let _ : Module.Free ℤ M.G := InitialModel.free a ht hu
  let _ : Module.Finite ℤ M.G := InitialModel.finite a ht hu
  have hg (L : List ℕ) : EntropyGain.GGMT (M.run L).G := by
    let _ := M.run_free L
    let _ := M.run_finite L
    exact hgg _
  have hest := huni M (total_weight a ht hu) (generated a ht hu) hg
  exact word_bound hA ht hu hm ho hsq hD ha hest C ((inv_le_comm₀ hc hr).mpr hC.le)

end Unity.WeightedField
