/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import LrrCompat.PMFUniform

public import QL.Prob.Pmf.Samples

/-! # Uniform laws on finite sets and types -/

public section

open Finset Function
open scoped ENNReal BigOperators

namespace PMF

variable {α β γ ι κ : Type*}

/-! ## On a finite set -/

section Finset

variable {s : Finset α} {t : Finset β} (hs : s.Nonempty) (ht : t.Nonempty)

theorem pr_legacyUniformOfFinset (p : α → Prop) [DecidablePred p] :
    (legacyUniformOfFinset s hs).prob {a | p a} = #(s.filter p) / #s := by
  simp [prob, toOuterMeasure_legacyUniformOfFinset_apply]

theorem map_legacyUniformOfFinset_apply [DecidableEq β] (f : α → β) (b : β) :
    (legacyUniformOfFinset s hs).map f b = #(s.filter (f · = b)) / #s := by
  simp [← toOuterMeasure_apply_singleton, toOuterMeasure_map_apply, toOuterMeasure_legacyUniformOfFinset_apply]

theorem ex_legacyUniformOfFinset (f : α → ℝ) : (legacyUniformOfFinset s hs).expectation f = 𝔼 a ∈ s, f a := by
  rw [expectation, tsum_eq_sum (s := s) (by simp +contextual [real]), expect_eq_sum_div_card, sum_div]
  exact sum_congr rfl (by simp +contextual [real, div_eq_inv_mul])

/-- A law that is constant on `s` and vanishes elsewhere is uniform on `s`. -/
theorem eq_legacyUniformOfFinset {μ : PMF α} {c : ℝ≥0∞} (h : ∀ a ∈ s, μ a = c) (h₀ : ∀ a ∉ s, μ a = 0) :
    μ = legacyUniformOfFinset s hs := by
  have total := μ.tsum_coe
  rw [tsum_eq_sum h₀, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_comm] at total
  ext a
  by_cases ha : a ∈ s <;> simp [*, ENNReal.eq_inv_of_mul_eq_one_left total]

/-- A map all of whose fibers have `c` points. -/
theorem map_legacyUniformOfFinset_of_card [DecidableEq β] {f : α → β} {c : ℕ} (hf : Set.MapsTo f s t)
    (h : ∀ b ∈ t, #(s.filter (f · = b)) = c) : (legacyUniformOfFinset s hs).map f = legacyUniformOfFinset t ht :=
  eq_legacyUniformOfFinset ht (fun b hb => by rw [map_legacyUniformOfFinset_apply, h b hb]) fun b hb => by
    rw [map_legacyUniformOfFinset_apply, filter_false_of_mem fun a ha (e : f a = b) => hb (e ▸ hf ha)]; simp

theorem map_legacyUniformOfFinset_of_bijOn {f : α → β} (hf : Set.BijOn f s t) :
    (legacyUniformOfFinset s hs).map f = legacyUniformOfFinset t ht := by
  classical
  refine map_legacyUniformOfFinset_of_card hs ht (c := 1) hf.mapsTo fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := hf.surjOn hb
  exact card_eq_one.2 ⟨a, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨ha, rfl⟩,
    fun x hx => hf.injOn (mem_filter.1 hx).1 ha (mem_filter.1 hx).2⟩⟩

theorem legacyUniformOfFinset_product :
    legacyUniformOfFinset (s ×ˢ t) (hs.product ht) =
      (legacyUniformOfFinset s hs).bind fun a => (legacyUniformOfFinset t ht).map (a, ·) := by
  ext ⟨a, b⟩
  rw [bind_map_prod_apply _ fun _ => legacyUniformOfFinset t ht]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [legacyUniformOfFinset_apply, ha, hb, ENNReal.mul_inv]

theorem pi_legacyUniformOfFinset [Fintype ι] [DecidableEq ι] {s : ι → Finset α} (h : ∀ i, (s i).Nonempty) :
    (pi fun i => legacyUniformOfFinset (s i) (h i)) = legacyUniformOfFinset (Fintype.piFinset s) (Fintype.piFinset_nonempty.2 h) :=
  eq_legacyUniformOfFinset _
    (fun _ hx => prod_congr rfl fun i _ => legacyUniformOfFinset_apply_of_mem _ (Fintype.mem_piFinset.1 hx i))
    fun x hx => (apply_eq_zero_iff ..).2 (by simpa [mem_support_pi, -mem_support_iff] using hx)

end Finset

/-! ## On a finite type -/

variable [Fintype α] [Nonempty α]

theorem real_uniform (a : α) : (legacyUniformOfFintype α).real a = (Fintype.card α : ℝ)⁻¹ := by simp [real]

theorem pr_uniform (p : α → Prop) [DecidablePred p] :
    (legacyUniformOfFintype α).prob {a | p a} = #{a | p a} / Fintype.card α := pr_legacyUniformOfFinset ..

theorem pr_uniform_natCard (A : Set α) : (legacyUniformOfFintype α).prob A = Nat.card A / Nat.card α := by
  classical
  rw [prob, toOuterMeasure_legacyUniformOfFintype_apply]
  simp

/-- A uniform value hits a given point with probability one over the number of points. -/
theorem pr_eq_of_map_uniform {μ : PMF γ} {f : γ → α} (h : μ.map f = legacyUniformOfFintype α) (a : α) :
    μ.prob {x | f x = a} = (Fintype.card α : ℝ)⁻¹ :=
  (pr_map μ f {a}).symm.trans (by rw [h, pr_singleton, real_uniform])

theorem ex_uniform (f : α → ℝ) : (legacyUniformOfFintype α).expectation f = 𝔼 a, f a := ex_legacyUniformOfFinset ..

theorem ex_uniform_eq_div (f : α → ℝ) : (legacyUniformOfFintype α).expectation f = (∑ a, f a) / Fintype.card α :=
  (ex_uniform f).trans (Fintype.expect_eq_sum_div_card f)

theorem pi_uniform [Fintype ι] [DecidableEq ι] : (pi fun _ : ι => legacyUniformOfFintype α) = legacyUniformOfFintype (ι → α) := by
  ext y
  simp [pi_apply, ENNReal.inv_pow]

/-- Some coordinates of a uniform vector. -/
theorem map_uniform_injective [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {f : κ → ι} (hf : f.Injective) :
    ((legacyUniformOfFintype (ι → α)).map fun x k => x (f k)) = legacyUniformOfFintype (κ → α) := by
  rw [← pi_uniform, map_pi_injective _ hf, pi_uniform]

theorem map_uniform_apply [Fintype ι] [DecidableEq ι] (i : ι) :
    ((legacyUniformOfFintype (ι → α)).map fun x => x i) = legacyUniformOfFintype α := by
  rw [← pi_uniform, map_pi_apply]

theorem uniform_eq_bind_update [Fintype ι] [DecidableEq ι] (i : ι) : legacyUniformOfFintype (ι → α) =
    (legacyUniformOfFintype α).bind fun a => (legacyUniformOfFintype (ι → α)).map (update · i a) := by
  simpa only [pi_uniform] using pi_eq_bind_update (fun _ : ι => legacyUniformOfFintype α) i

theorem samples_uniform {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    (legacyUniformOfFintype α).samples n = (legacyUniformOfFintype (Fin n → α)).map List.ofFn := by
  rw [samples, pi_uniform]

variable [Fintype β] [Nonempty β]

theorem map_uniform_of_bijective {f : α → β} (hf : f.Bijective) : (legacyUniformOfFintype α).map f = legacyUniformOfFintype β :=
  map_eq_of_bijective hf (by simp [Fintype.card_of_bijective hf])

theorem map_uniform_equiv (e : α ≃ β) : (legacyUniformOfFintype α).map e = legacyUniformOfFintype β :=
  map_uniform_of_bijective e.bijective

theorem uniform_prod :
    legacyUniformOfFintype (α × β) = (legacyUniformOfFintype α).bind fun a => (legacyUniformOfFintype β).map (a, ·) :=
  legacyUniformOfFinset_product ..

theorem map_fst_uniform : (legacyUniformOfFintype (α × β)).map Prod.fst = legacyUniformOfFintype α := by
  simp only [uniform_prod, pmf]

theorem ex_uniform_comp {f : α → β} (hf : f.Bijective) (g : β → ℝ) :
    ((legacyUniformOfFintype α).expectation fun a => g (f a)) = (legacyUniformOfFintype β).expectation g := by
  rw [← ex_map_eq, map_uniform_of_bijective hf]

theorem ex_uniform_prod (g : α × β → ℝ) : (legacyUniformOfFintype (α × β)).expectation g =
    (legacyUniformOfFintype α).expectation fun a => (legacyUniformOfFintype β).expectation fun b => g (a, b) := by
  rw [uniform_prod, HasEx.ex_bind]
  simp only [ex_map_eq]

end PMF
