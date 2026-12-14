module

public import UnityRelations.RationalBasesSeed
public import Mathlib.Algebra.Module.Submodule.Union

/-!
A putative partition vanishing on every relation gives a rational linear map
which is either zero or the identity on each vector. The prime rows rule out
such a partition, and finite subspace avoidance supplies one witness.
-/

@[expose] public section
noncomputable section

namespace Unity.Variable.BasisCount
open Finset Submodule Module Unity.FieldAxes

variable {n q k : ℕ}

/-- Descend a partial sum to the image, then extend it to the ambient space. -/
private theorem factor {D : Type} [AddCommGroup D] [Module ℚ D] (f g : D →ₗ[ℚ] ℂ)
    (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ L : ℂ →ₗ[ℚ] ℂ, ∀ c, L (f c) = g c := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L, hL⟩ := (g.comp r).exists_extend
  refine ⟨L, fun c => ?_⟩
  have he : f (r (f.rangeRestrict c)) = f c :=
    congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict c))
  have hd : g (r (f.rangeRestrict c) - c) = 0 :=
    h (show r (f.rangeRestrict c) - c ∈ LinearMap.ker f from
      LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self]))
  rw [map_sub, sub_eq_zero] at hd
  exact (LinearMap.congr_fun hL (f.rangeRestrict c)).trans hd

def Diagonal (L : ℂ →ₗ[ℚ] ℂ) (x : ℂ) : Prop := L x = x ∨ L x = 0

theorem witness {z : Fin k → ℂ} (hk : 1 < k) (hnz : ∀ i, z i ≠ 0)
    (h1 : 1 ∈ Set.range z)
    (hconn : ∀ L : ℂ →ₗ[ℚ] ℂ, L 1 = 1 → (∀ i, Diagonal L (z i)) → ∀ i, L (z i) = z i) :
    ∃ b : Fin k → ℚ, (∀ i, b i ≠ 0) ∧ Minimal (fun i => (b i : ℂ) * z i) := by
  classical
  let J := {I : Finset (Fin k) // I.Nonempty ∧ I ≠ univ}
  let f := Fintype.linearCombination ℚ z
  let v (I : J) (i : Fin k) := if i ∈ I.val then z i else 0
  let g (I : J) := Fintype.linearCombination ℚ (v I)
  let p (I : J) := LinearMap.ker ((g I).domRestrict (LinearMap.ker f))
  have hproper (I : J) : p I ≠ ⊤ := by
    intro htop
    have hl : LinearMap.ker f ≤ LinearMap.ker (g I) := by
      intro c hc
      change (⟨c, hc⟩ : LinearMap.ker f) ∈ p I
      rw [htop]
      trivial
    obtain ⟨L, hL⟩ := factor f (g I) hl
    have ha (i : Fin k) : L (z i) = v I i := by
      simpa only [f, g, Fintype.linearCombination_apply_single, one_smul] using
        hL (Pi.single i 1)
    have hd (i : Fin k) : Diagonal L (z i) := by
      unfold Diagonal
      rw [ha]
      by_cases hi : i ∈ I.val <;> simp [v, hi]
    obtain ⟨j, hj⟩ := h1
    rcases hd j with h | h
    · have hall := hconn L (by rwa [← hj]) hd
      apply I.property.2
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      have hh := hall i
      simp only [ha, v, hi, ↓reduceIte] at hh
      exact hnz i hh.symm
    · let L' : ℂ →ₗ[ℚ] ℂ := LinearMap.id - L
      have hfix : L' 1 = 1 := by simp [L', ← hj, h]
      have hd' (i) : Diagonal L' (z i) := by
        rcases hd i with h' | h' <;> simp [Diagonal, L', h']
      obtain ⟨i, hi⟩ := I.property.1
      have hh := hconn L' hfix hd' i
      simp only [L', LinearMap.sub_apply, LinearMap.id_apply, ha, v, hi, ↓reduceIte, sub_self] at hh
      exact hnz i hh.symm
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hproper
  have hall (I : Finset (Fin k)) (hi : I.Nonempty) (hn : I ≠ univ) :
      (∑ i ∈ I, (b.val i : ℂ) * z i) ≠ 0 := by
    have h : g ⟨I, hi, hn⟩ b.val ≠ 0 := hb ⟨I, hi, hn⟩
    simpa only [g, Fintype.linearCombination_apply, v, smul_ite, smul_zero,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Rat.smul_def] using h
  refine ⟨b.val, fun i hi => ?_, ?_, hall⟩
  · have hne : ({i} : Finset (Fin k)) ≠ univ := by
      intro h
      have hc := congrArg Finset.card h
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      omega
    exact hall {i} (Finset.singleton_nonempty _) hne (by simp [hi])
  · have h : f b.val = 0 := b.property
    simpa only [f, Fintype.linearCombination_apply, Rat.smul_def] using h

end Unity.Variable.BasisCount
