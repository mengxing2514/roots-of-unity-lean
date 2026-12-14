module

public import UnityRelations.HeightUpperDom

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

/-- At order one every integer label is in the image of the same
integer lattice, even when it is not one of the harmonic labels. -/
theorem initial_dom (b : Band) : ∃ e : Realisation 1 b.M, Dom b.H e (rate b.K) := by
  let e : Realisation 1 b.M := {
    emb := Int.castAddHom ℂ
    inj := Int.cast_injective
    ground x := IntermediateField.intCast_mem _ (x : ℤ)
    covers s hs := by
      apply AddMonoidHom.mem_range.mp
      apply AddSubgroup.multiset_sum_mem
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      have he : z.2 = 1 := by simpa using hs z hz
      rw [he, mul_one]
      exact ⟨z.1, rfl⟩ }
  refine ⟨e, ?_⟩
  intro v A hA
  by_cases hv : v = 0
  · subst v
    rw [b.M.normal.one]
    exact empty_cost b.H A (n := 1) (fun s hs => by
      simpa only [map_zero] using (hA s hs).1) (rate_pos b.Kpos).le
  let z : ℤ := v
  have hsub : A ⊆ {({(z, 1)} : Word ℤ)} := by
    intro s hs
    have hsum : (values coeff s).sum = (z : ℂ) := (hA s hs).1.2.1
    rcases at_one (hA s hs).1.1 (hA s hs).2 with rfl | ⟨j, rfl⟩
    · have hz : z = 0 := by simpa [values, eq_comm] using hsum
      exact (hv hz).elim
    · have he : j = z := by simpa [values, coeff] using hsum
      subst j
      exact mem_singleton_self _
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun s _ _ => pow_nonneg (rate_pos b.Kpos).le (cost b.H s))).trans ?_
  rw [sum_singleton]
  simpa only [cost, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_singleton,
    Multiset.sum_singleton] using b.lower z

theorem on_axes (b : Band) {m : ℕ} (hsq : Squarefree m) (L : List ℕ)
    (hp : ∀ p ∈ L, p.Prime) (hd : L.prod ∣ m) :
    ∃ j : Realisation L.prod (b.M.run L),
      Dom b.H j (cut b.M.moments (2 * rate b.K) L) := by
  have ht : 0 < 2 * rate b.K := mul_pos (by norm_num) (rate_pos b.Kpos)
  induction L with
  | nil =>
    rw [cut, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact initial_dom b
  | cons p L ih =>
    obtain ⟨hprime,hL⟩ := List.forall_mem_cons.mp hp
    obtain _ | d := p
    · exact (Nat.not_prime_zero hprime).elim
    have hn : 0 < L.prod := List.prod_pos fun p h => (hL p h).pos
    rw [List.prod_cons, mul_comm] at hd ⊢
    obtain ⟨j,hj⟩ := ih hL ((Nat.dvd_mul_right ..).trans hd)
    have hnd := fresh_not_dvd hsq hprime hd
    have h0 : 0 ∉ L := fun h => Nat.not_prime_zero (hL _ h)
    have step := hj.step (cut_pos _ ht L).le (slice hn hprime) hn hprime hd hnd
    rw [cut, b.M.moments_E h0 (Nat.succ_pos d)]
    exact ⟨_, step⟩

end Unity.HeightUpper.Scalar
end
