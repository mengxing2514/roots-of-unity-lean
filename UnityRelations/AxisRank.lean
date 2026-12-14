module

public import UnityRelations.AxisRankDefs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Rank growth under a new axis

Permute the d + 1 coordinates before taking differences from coordinate zero.
A transposition with zero extracts a vector constant except for one doubled
coordinate. Summing these vectors isolates (d + 1) times the chosen entry in
each position. This works over the integers without dividing in the lattice.
-/

namespace Unity.Correlation

noncomputable section

variable {ι G : Type*} [AddCommGroup G] {d n : ℕ}
variable {a : ι → G} {t : ι → ℝ}

private def pad (x : Fin d → G) : Fin (d + 1) → G := Fin.cases 0 x

private theorem pad_zero (x : Fin d → G) : pad x 0 = 0 := by simp [pad]

private theorem pad_succ (x : Fin d → G) (i : Fin d) : pad x i.succ = x i := by
  simp [pad]

private theorem pad_add (x y : Fin d → G) (i : Fin (d + 1)) :
    pad (x + y) i = pad x i + pad y i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [pad_zero, add_zero]
  · simp only [pad_succ, Pi.add_apply]

private def permute (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → G) (i : Fin d) : G :=
  pad x (σ i.succ) - pad x (σ 0)

private theorem pad_permute (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → G)
    (j : Fin (d + 1)) : pad (permute σ x) j = pad x (σ j) - pad x (σ 0) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [pad_zero, sub_self]
  · rw [pad_succ]
    rfl

private theorem permute_inv (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → G) :
    permute σ.symm (permute σ x) = x := by
  funext i
  change pad (permute σ x) (σ.symm i.succ) - pad (permute σ x) (σ.symm 0) = x i
  rw [pad_permute, pad_permute, sub_sub_sub_cancel_right, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, pad_zero, sub_zero, pad_succ]

private def permuteEquiv (σ : Equiv.Perm (Fin (d + 1))) :
    (Fin d → G) ≃ₗ[ℤ] (Fin d → G) :=
  AddEquiv.toIntLinearEquiv
    { toFun := permute σ
      invFun := permute σ.symm
      left_inv := permute_inv σ
      right_inv := permute_inv σ.symm
      map_add' := by
        intro x y
        funext i
        simp only [permute, pad_add, Pi.add_apply]
        abel }

private theorem pad_axis (a : ι → G) (j : Fin (d + 1) × ι) (k : Fin (d + 1)) :
    pad (axis a d j) k =
      (if j.1 = k then a j.2 else 0) - (if j.1 = 0 then a j.2 else 0) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [pad_zero, sub_self]
  · rw [pad_succ]
    rfl

private theorem permute_axis (a : ι → G) (σ : Equiv.Perm (Fin (d + 1)))
    (j : Fin (d + 1) × ι) :
    permuteEquiv (G := G) σ (axis a d j) = axis a d (σ.symm j.1, j.2) := by
  funext i
  change pad (axis a d j) (σ i.succ) - pad (axis a d j) (σ 0) = _
  rw [pad_axis, pad_axis, sub_sub_sub_cancel_right]
  simp only [axis, Equiv.symm_apply_eq]

private def crest (i : Fin d) (g : G) (j : Fin d) : G :=
  g + if i = j then g else 0

private theorem extract_crest (x : Fin d → G) (i : Fin d) :
    x - permute (Equiv.swap i.succ 0) x = crest i (x i) := by
  funext j
  rw [Pi.sub_apply, permute, Equiv.swap_apply_right, pad_succ]
  by_cases hij : i = j
  · subst j
    rw [Equiv.swap_apply_left, pad_zero]
    simp [crest]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hij (Fin.succ_inj.mp h).symm)
        (Fin.succ_ne_zero j), pad_succ]
    simp only [crest, ite_eq_right hij, add_zero]
    abel

private theorem transport (x : Fin d → G) (i j : Fin d) :
    permute (Equiv.swap j.succ i.succ) x j = x i := by
  rw [permute, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero j))
      (Ne.symm (Fin.succ_ne_zero i)), pad_succ, pad_zero, sub_zero]

private theorem isolate (i : Fin d) (g : G) :
    (Pi.single i ((d + 1) • g) : Fin d → G) =
      (d + 1) • crest i g - ∑ j : Fin d, crest j g := by
  funext k
  have hsum : (∑ j : Fin d, crest j g k) = (d + 1) • g := by
    simp [crest, Finset.sum_add_distrib, add_smul]
  rw [Pi.single_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, hsum]
  by_cases h : i = k
  · subst k
    simp [crest, smul_add]
  · simp [crest, h, Ne.symm h]

private def core (V : Submodule ℤ (Fin d → G)) : Submodule ℤ G :=
  ⨅ i : Fin d, V.comap (LinearMap.single ℤ (fun _ : Fin d => G) i)

private theorem mem_core (V : Submodule ℤ (Fin d → G)) (x : G) :
    x ∈ core V ↔ ∀ i, (Pi.single i x : Fin d → G) ∈ V := by
  simp only [core, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.single_apply]

private theorem core_ne_bot [Module.Free ℤ G] {V : Submodule ℤ (Fin d → G)}
    (hV : V ≠ ⊥)
    (hperm : ∀ σ : Equiv.Perm (Fin (d + 1)), ∀ x ∈ V, permute σ x ∈ V) :
    core V ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx0 (funext h)
  have hw (j : Fin d) : crest j (x i) ∈ V := by
    let y := permute (Equiv.swap j.succ i.succ) x
    have hy : y ∈ V := hperm _ x hx
    have hyj : y j = x i := transport x i j
    rw [← hyj, ← extract_crest]
    exact V.sub_mem hy (hperm _ y hy)
  have hsum : (∑ j : Fin d, crest j (x i)) ∈ V := V.sum_mem (fun j _ => hw j)
  have hn : ((d + 1 : ℕ) : ℤ) ≠ 0 := by omega
  refine (Submodule.ne_bot_iff _).2
    ⟨((d + 1 : ℕ) : ℤ) • x i, ?_, smul_ne_zero hn hi⟩
  rw [Nat.cast_smul_eq_nsmul, mem_core]
  intro j
  rw [isolate]
  have hmul := V.smul_mem ((d + 1 : ℕ) : ℤ) (hw j)
  rw [Nat.cast_smul_eq_nsmul] at hmul
  exact V.sub_mem hmul hsum

private theorem core_rank [Module.Free ℤ G] [Module.Finite ℤ G]
    (V : Submodule ℤ (Fin d → G)) :
    Module.finrank ℤ (core V) * d ≤ Module.finrank ℤ V := by
  let F : (Fin d → core V) →ₗ[ℤ] V :=
    { toFun := fun x => ⟨fun i => (x i : G), by
        rw [← Finset.univ_sum_single (fun i => (x i : G))]
        exact V.sum_mem (fun i _ => (mem_core V _).mp (x i).property i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective F := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype ℤ (M := fun _ : Fin d => core V)] at hr
  simpa [Nat.mul_comm] using hr

/-- The initial rank estimate is independent of the labels and their weights. -/
theorem axisRank_one [Module.Free ℤ G] [Module.Finite ℤ G] (a : ι → G) (t : ι → ℝ) :
    AxisRank a t 1 := by
  intro V hV _
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hne' : (⟨x, hx⟩ : V) ≠ 0 := fun h => hne (congrArg Subtype.val h)
  exact (Module.finrank_pos_iff_exists_ne_zero (R := ℤ) (M := V)).mpr ⟨_, hne'⟩

/-- The symmetry rank grows by the dimension of the new quotient axis. -/
theorem AxisRank.step_all [Module.Free ℤ G] [Module.Finite ℤ G]
    (h : AxisRank a t n) (d : ℕ) :
    AxisRank (axis a d) (axisT t d) (n * d) := by
  intro V hV hstable
  have hperm (σ : Equiv.Perm (Fin (d + 1))) : ∀ x ∈ V, permute σ x ∈ V := by
    exact hstable (permuteEquiv σ) (Equiv.prodCongr σ.symm (Equiv.refl ι))
      (permute_axis a σ) (fun _ => rfl)
  refine (Nat.mul_le_mul_right d (h (core V) (core_ne_bot hV hperm) ?_)).trans (core_rank V)
  intro T e he ht x hx
  let U : (Fin d → G) ≃ₗ[ℤ] (Fin d → G) :=
    LinearEquiv.piCongrRight (φ := fun _ : Fin d => G) (ψ := fun _ => G) (fun _ => T)
  let f := Equiv.prodCongr (Equiv.refl (Fin (d + 1))) e
  have hU (j : Fin (d + 1) × ι) : U (axis a d j) = axis a d (f j) := by
    funext i
    change T (axis a d j i) = axis a d (j.1, e j.2) i
    simp only [axis, map_sub, apply_ite T, he, map_zero]
  apply (mem_core V _).mpr
  intro i
  have hi := hstable U f hU (fun j => ht j.2) _ ((mem_core V _).mp hx i)
  have heq : U (Pi.single i x) = Pi.single i (T x) := by
    funext j
    change T ((Pi.single i x : Fin d → G) j) = _
    simp only [Pi.single_apply, apply_ite T, map_zero]
  rw [heq] at hi
  exact hi

/-- The form used when the axis comes from an odd prime. -/
theorem AxisRank.step [Module.Free ℤ G] [Module.Finite ℤ G]
    (h : AxisRank a t n) (_hd : 2 ≤ d) :
    AxisRank (axis a d) (axisT t d) (n * d) :=
  h.step_all d

end

end Unity.Correlation
