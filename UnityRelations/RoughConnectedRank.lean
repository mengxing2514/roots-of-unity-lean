module

public import UnityRelations.RoughConnectedTensor

/-!
The dual of the left span embeds, by weighted evaluation, into the kernel
of the right endpoint map. Rank and nullity give the sum bound.
-/

@[expose] public section
noncomputable section

namespace Unity.RoughConnected
open Finset Module Submodule
open scoped Classical

variable {n d : ℕ} {ι : Type} [Fintype ι] {S : Finset ℂ}

theorem tensor_rank (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    {x y : ι → ℂ} (hx : ∀ i, x i ^ n = 1) (hy : ∀ i, y i ^ d = 1)
    (c : ι → ℚ) (hcn : ∀ i, c i ≠ 0) (h : (∑ i, (c i : ℂ) * (x i * y i)) = 0) :
    finrank ℚ (span ℚ (Set.range x)) + finrank ℚ (span ℚ (Set.range y)) ≤ Fintype.card ι := by
  let D := span ℚ (Set.range x)
  let _ : Module.Finite ℚ D := Module.Finite.span_of_finite ℚ (Set.finite_range x)
  let v : ι → D := fun i => ⟨x i, subset_span (Set.mem_range_self i)⟩
  let H := Fintype.linearCombination ℚ y
  let t : (D →ₗ[ℚ] ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun L i => c i * L (v i)
      map_add' := by
        intro L P
        funext i
        simp only [LinearMap.add_apply, Pi.add_apply, mul_add]
      map_smul' := by
        intro a L
        funext i
        simp only [RingHom.id_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          mul_left_comm] }
  have ht (L : D →ₗ[ℚ] ℚ) : t L ∈ LinearMap.ker H := by
    obtain ⟨f, hf⟩ := L.exists_extend
    let g := (Algebra.linearMap ℚ ℂ).comp f
    have he (i) : g (x i) = (L (v i) : ℂ) := by
      have h' : f (x i) = L (v i) := LinearMap.congr_fun hf (v i)
      simp [g, h']
    have hs := tensor_sum hn hd hc hx hy c h g
    change (∑ i, (c i * L (v i)) • y i) = 0
    simpa only [he, Rat.smul_def, Rat.cast_mul, mul_assoc] using hs
  have hin : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro L hL
    obtain ⟨f, hf⟩ := L.exists_extend
    have hle : D ≤ LinearMap.ker f := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : c i * L (v i) = 0 := congrFun hL i
      exact (LinearMap.congr_fun hf (v i)).trans ((mul_eq_zero.mp hi).resolve_left (hcn i))
    exact LinearMap.ext fun a => (LinearMap.congr_fun hf a).symm.trans (hle a.property)
  have he : Function.Injective (t.codRestrict (LinearMap.ker H) ht) :=
    fun _ _ h' => hin (congrArg Subtype.val h')
  have hi := LinearMap.finrank_le_finrank_of_injective he
  rw [finrank_linearMap_self] at hi
  have hr := H.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_pi] at hr
  rw [add_comm]
  exact (Nat.add_le_add_left hi _).trans_eq hr

theorem range_image (S : Finset ℂ) (f : ℂ → ℂ) :
    Set.range (fun i : S => f i.val) = (S.image f : Set ℂ) := by
  ext y
  simp

theorem connected_sum (hc : n.Coprime d) (hz : ∀ z ∈ S, z ^ (n * d) = 1)
    {b : ℂ → ℚ} (hs : (∑ z ∈ S, (b z : ℂ) * z) = 0) :
    (∑ i : S, (b i.val : ℂ) * (proj n d i.val * proj d n i.val)) = 0 := by
  rw [← sum_coe_sort S (fun z => (b z : ℂ) * z)] at hs
  apply Eq.trans _ hs
  exact Finset.sum_congr rfl fun i _ => by rw [proj_mul_proj hc (hz i.val i.property)]

theorem rankbudget (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hz : ∀ z ∈ S, z ^ (n * d) = 1) (hS : Connected S) (hcard : 2 ≤ S.card) :
    rank (S.image (proj n d)) + rank (S.image (proj d n)) ≤ S.card := by
  rcases hS.2 with h | ⟨b, hb, he, _⟩
  · omega
  have h := tensor_rank hn hd hc (x := fun i : S => proj n d i.val)
    (y := fun i : S => proj d n i.val) (fun i => proj_pow hc (hz i.val i.property))
    (fun i => proj_pow_right hc (hz i.val i.property)) (fun i => b i.val)
    (fun i => hb i.val i.property) (connected_sum hc hz he)
  rw [range_image, range_image, Fintype.card_coe] at h
  exact h

end Unity.RoughConnected
