module

public import UnityRelations.ProbeMapAxis

/-!
# Detection on a squarefree order

At the next prime at least p − 1 reflections leave some nonzero pair
difference. For each such reflection one good difference suffices to
apply the induction hypothesis.
-/

@[expose] public section
noncomputable section
namespace Unity.ProbeMap
open Unity.CyclotomicSlice Unity.WeightedField Finset
open scoped Classical

variable {d p : ℕ}

theorem sparse_step [NeZero p] {Ω I : Type} [Fintype Ω] [Fintype I]
    (hd : 0 < d) (hp : p.Prime) (hc : d.Coprime p)
    (S : Slice d p) {T : Ω → ℂ → I → ℤ} (hT : Sparse d T) :
    Sparse (d * p) (step S T) := by
  refine ⟨fun ω z _ => step_bound S hT ω z, ?_⟩
  intro E hE ι _ a y ha hy
  have hsub : Fresh E d := by
    intro n l hn hl hdiv hln V x hx
    exact hE hn hl (hdiv.trans (Nat.dvd_mul_right d p)) hln V x hx
  have ht (t b : Fin p) := hT.test hsub (adjust S a y t b) (fun i => tail S (y i))
    (adjust_mem S a y ha t b) (fun i => tail_root S (y i))
  have hk := total_iff hE hd hp hc S a y ha hy
  constructor
  · rintro hz ⟨t, ω⟩ ⟨b, j⟩
    rw [step_eval]
    apply (ht t b).1 _ ω j
    rw [adjust_total, (hk.mp hz) b (t - b), sub_self, ite_self]
  · intro hn
    let W := total S a y
    let G := univ.filter (fun t : Fin p => ∃ b, b < t - b ∧ W b ≠ W (t - b))
    have hg : p - 1 ≤ G.card := many_contrasts hp W (fun h => hn (hk.mpr h))
    apply count_branches hp hc G hg
    intro t ht'
    obtain ⟨b, hb, hn'⟩ := (Finset.mem_filter.mp ht').2
    have hv : (∑ i, adjust S a y t b i * tail S (y i)) ≠ 0 := by
      rw [adjust_total, ite_eq_left hb]
      exact sub_ne_zero.mpr hn'
    refine ((ht t b).2 hv).trans (Nat.mul_le_mul_left d (Finset.card_le_card ?_))
    intro ω hω
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (b,j), ?_⟩
    rw [step_eval]
    exact hj

theorem sparse_one : Sparse 1 (fun (_ : Unit) (_ : ℂ) (_ : Unit) => (1 : ℤ)) := by
  refine ⟨fun _ _ _ => by simp, ?_⟩
  intro E hE ι _ a y ha hy
  have he (i) : y i = 1 := by simpa using hy i
  simp only [he, mul_one, Int.cast_one]
  constructor
  · exact fun h _ _ => h
  · intro hn
    simp [hn]

theorem sparse_exists (hd : Squarefree d) :
    ∃ Ω I : Type, ∃ _ : Fintype Ω, ∃ _ : Fintype I, Nonempty Ω ∧
      ∃ T : Ω → ℂ → I → ℤ, Sparse d T := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : d = 1
    · subst d
      exact ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, _, sparse_one⟩
    obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd h
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let m := d / p
    have hd' : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hd' hp') hp.pos
    have hlt : m < d := Nat.div_lt_self hd' hp.one_lt
    have he : m * p = d := Nat.div_mul_cancel hp'
    have hsq : Squarefree (m * p) := he.symm ▸ hd
    obtain ⟨Ω, I, fΩ, fI, hΩ, T, ht⟩ := ih m hlt hsq.of_mul_left
    rw [← he]
    exact ⟨Fin p × Ω, Fin p × I, inferInstance, inferInstance, inferInstance, _,
      sparse_step hm hp (Nat.coprime_of_squarefree_mul hsq) (slice hm hp) ht⟩

end Unity.ProbeMap
end
