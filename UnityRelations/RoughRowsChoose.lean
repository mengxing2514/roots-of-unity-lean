module

public import UnityRelations.RoughRowsRecover
public import UnityRelations.RoughModuli
public import UnityRelations.RoughGreedy
public import UnityRelations.RoughExceptions
public import UnityRelations.RoughSupport
public import UnityRelations.RoughRank
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Passing between the two large prime cutoffs

At the higher cutoff the weights of the projected roots are their
multiplicities in the original multiset. The omitted weight is exactly
the number of exceptional occurrences.
-/
noncomputable section
namespace Unity.RoughRows
open Unity.RoughConnected Unity.RoughModuli Unity.RoughExceptions Finset
open scoped Classical

variable {N n t : ℕ} {P : Set ℕ} {M E : Multiset ℂ} {S₀ B : Finset ℂ}

private theorem weights (n t : ℕ) (M : Multiset ℂ) (U : Finset ℂ) :
    (outside n t U M).card + (∑ z ∈ U, (M.filter fun x => proj n t x = z).card) = M.card := by
  rw [← sum_coe_sort U (fun z => (M.filter fun x => proj n t x = z).card)]
  exact length_eq n t U M

/-- The weighted selection theorem counts repeats, including when
a single projection accounts for many different roots. -/
theorem choose_projected (n t : ℕ) (M : Multiset ℂ) {δ : ℝ}
    (h : ∀ T ⊆ M.toFinset.image (proj n t), (1-δ) * (T.card : ℝ) ≤ (rank T : ℝ)) :
    ∃ B ⊆ M.toFinset.image (proj n t), LinearIndepOn ℚ id (B : Set ℂ) ∧
      (∀ x ∈ M.toFinset.image (proj n t), x ∈ Submodule.span ℚ (B : Set ℂ)) ∧
      ((outside n t B M).card : ℝ) ≤ δ * M.card := by
  let U := M.toFinset.image (proj n t)
  let w (z : ℂ) := (M.filter fun x => proj n t x = z).card
  have hfull : outside n t U M = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro z hz
    obtain ⟨hm,ho⟩ := Multiset.mem_filter.mp hz
    exact ho (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hm))
  have htot : (∑ z ∈ U, w z) = M.card := by
    have he := weights n t M U
    rw [hfull,Multiset.card_zero,zero_add] at he
    exact he
  obtain ⟨B,hB,hi,hs,hw⟩ := RoughGreedy.weighted U w h
  refine ⟨B,hB,hi,hs,?_⟩
  rw [← Nat.cast_sum,← Nat.cast_sum,htot] at hw
  have he : ((outside n t B M).card : ℝ) + ((∑ z ∈ B, w z : ℕ) : ℝ) = M.card := by
    exact_mod_cast weights n t M B
  linarith only [hw,he]

private theorem prime_large (P : Set ℕ) (N : ℕ) (p : ℕ)
    (hp : p.Prime) (hd : p ∣ a P N) : Y N < (p : ℝ) := by
  have hmem := hp.mem_primeFactors hd (a_pos P N).ne'
  apply A_large P N p
  simpa only [a,RoughSplit.modulus,Nat.primeFactors_prod (A_primes P N)] using hmem

theorem projection_subset (P : Set ℕ)
    (hr : ∀ z ∈ M, z^((a P N*b P N)*d P N) = 1 ∧ proj (a P N*b P N) (d P N) z ∈ S₀) :
    M.toFinset.image (proj (a P N) (b P N*d P N)) ⊆ S₀.image (proj (a P N) (b P N)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hs⟩ := hr z (Multiset.mem_toFinset.mp hz)
  exact mem_image.mpr ⟨_,hs,RoughSupport.proj_comp (coprime_ab P N) (coprime_ab_d P N) hp⟩

theorem choose_basis (P : Set ℕ) {N : ℕ} (hN : 2 ≤ N) (hY : 2 < Y N)
    {S₀ : Finset ℂ} (hs : S₀.card ≤ N) {M : Multiset ℂ} (hm : M.card ≤ N)
    (hr : ∀ z ∈ M, z^((a P N*b P N)*d P N) = 1 ∧ proj (a P N*b P N) (d P N) z ∈ S₀) :
    ∃ B ⊆ S₀.image (proj (a P N) (b P N)), LinearIndepOn ℚ id (B : Set ℂ) ∧
      ((outside (a P N) (b P N*d P N) B M).card : ℝ) ≤ delta N * N := by
  let U := M.toFinset.image (proj (a P N) (b P N*d P N))
  have hsub := projection_subset P hr
  have hu : U.card ≤ N := (card_le_card hsub).trans (card_image_le.trans hs)
  have hthin (T : Finset ℂ) (hT : T ⊆ U) :
      (1 - delta N) * (T.card : ℝ) ≤ (rank T : ℝ) := by
    have hle := (card_le_card hT).trans hu
    refine RoughRank.thin (n := N) hY (a_squarefree P N) (prime_large P N) ?_ (by omega)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hT hx)
    have hpow := (hr z (Multiset.mem_toFinset.mp hz)).1
    rw [Nat.mul_assoc] at hpow
    exact proj_pow (coprime_a_bd P N) hpow
  obtain ⟨B,hB,hi,_,he⟩ := choose_projected (a P N) (b P N*d P N) M hthin
  exact ⟨B,hB.trans hsub,hi,he.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (delta_nonneg hN))⟩

theorem outside_inherits (P : Set ℕ)
    (hr : ∀ z ∈ M, z^((a P N*b P N)*d P N) = 1 ∧ proj (a P N*b P N) (d P N) z ∈ S₀)
    (ho : outside (a P N) (b P N*d P N) B M = E) :
    ∀ z ∈ E, z^((a P N*b P N)*d P N) = 1 ∧ proj (a P N*b P N) (d P N) z ∈ S₀ := by
  rw [← ho]
  exact fun z hz => hr z (Multiset.mem_filter.mp hz).1

/-- The chosen basis may vary with the multiset. All exceptional
multisets together are counted using the first projection only. -/
theorem count_outside (P : Set ℕ) (hN : 2 ≤ N) (hs : S₀.card ≤ N)
    (F : Finset (Multiset ℂ)) (pick : Multiset ℂ → Finset ℂ)
    (hr : ∀ M ∈ F, ∀ z ∈ M, z^((a P N*b P N)*d P N) = 1 ∧
      proj (a P N*b P N) (d P N) z ∈ S₀)
    (hsmall : ∀ M ∈ F, ((outside (a P N) (b P N*d P N) (pick M) M).card : ℝ) ≤
      delta N * N) :
    ((F.image (fun M => outside (a P N) (b P N*d P N) (pick M) M)).card : ℝ) ≤
      Real.exp 16 ^ N := by
  refine RoughExceptions.count hN (Nat.mul_pos (a_pos P N) (b_pos P N)) (d_pos P N)
    (coprime_ab_d P N) (log_d P N) hs ?_
  intro E hE
  obtain ⟨M,hM,ho⟩ := mem_image.mp hE
  exact ⟨ho ▸ hsmall M hM,outside_inherits P (hr M hM) ho⟩

end Unity.RoughRows
end
