module

public import UnityRelations.RationalBasesBridge

/-! Propagation from the fixed circuit to every chosen row and every extra root. -/

@[expose] public section
noncomputable section

namespace Unity.Variable.BasisCount
open Finset Submodule Module Unity.FieldAxes

variable {n q b k : ℕ}

def Rows.Allowed (T : Rows n q) (w : ℂ) : Prop :=
  ∃ (j : Fin (q - 1)) (x : ℂ), x ^ n = 1 ∧ w = T.a j * x

theorem Rows.root (T : Rows n q) {w : ℂ} (h : T.Allowed w) : w ^ (n * q) = 1 := by
  obtain ⟨j, x, hx, rfl⟩ := h
  exact row_root (T.prim j) hx

theorem Rows.order (T : Rows n q) (hc : n.Coprime q) {w : ℂ} (h : T.Allowed w)
    {l : ℕ} (hl : w ^ l = 1) : q ∣ l := by
  obtain ⟨j, x, hx, rfl⟩ := h
  exact row_order hc (T.prim j) hx hl

private theorem fix_span {ι : Type} [Fintype ι] {v : ι → ℂ}
    (L : ℂ →ₗ[ℚ] ℂ) (h : ∀ i, L (v i) = v i)
    {x : ℂ} (hx : x ∈ span ℚ (Set.range v)) : L x = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  simp only [map_sum, map_smul, h]

theorem Seed.fix (C : Seed n) (hn : 0 < n) (L : ℂ →ₗ[ℚ] ℂ)
    (h1 : L 1 = 1) (hc : ∀ i, Diagonal L (C.c i)) {x : ℂ} (hx : x ^ n = 1) :
    L x = x := by
  classical
  have hs : L (∑ i, C.c i) = ∑ i, C.c i := by
    rcases C.total with h | h <;> simp [h, h1]
  let f := fun i => if L (C.c i) = C.c i then (1 : ℚ) else 0
  have hf (i) : f i • C.c i = L (C.c i) := by
    by_cases hi : L (C.c i) = C.c i
    · simp [f, hi]
    · have h0 := (hc i).resolve_left hi
      simp only [f, hi, ↓reduceIte, zero_smul]
      exact h0.symm
  have he : (∑ i, f i • C.c i) = ∑ i, (1 : ℚ) • C.c i := by
    simp only [hf, one_smul, ← map_sum, hs]
  have hall (i) : L (C.c i) = C.c i := by
    rw [← hf, Fintype.linearIndependent_iffₛ.mp C.ind f (fun _ => 1) he i, one_smul]
  exact fix_span L hall (spans_roots hn (Fintype.card_fin _) (fun i => (C.prim i).pow_eq_one)
    C.ind hx)

private theorem Rows.split (T : Rows n q) {w : Fin b → ℂ} (hw : ∀ i, T.Allowed (w i))
    (L : ℂ →ₗ[ℚ] ℂ) (hd : ∀ i, Diagonal L (w i))
    {x : ℂ} (hx : x ∈ span ℚ (Set.range w)) :
    ∃ y : Fin (q - 1) → F n, (∑ i, y i • T.a i) = L x ∧
      ∀ i, L (y i • T.a i) = y i • T.a i := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨i, t, ht, h⟩ := hw j
    rcases hd j with hj | hj
    · let s : F n := ⟨t, mem_F ht⟩
      have he : s • T.a i = w j := by rw [h, IntermediateField.smul_def, smul_eq_mul, mul_comm]
      refine ⟨Pi.single i s, ?_, ?_⟩
      · rw [← Fintype.linearCombination_apply, Fintype.linearCombination_apply_single, he, hj]
      · intro k
        by_cases hki : k = i
        · subst k
          rw [Pi.single_eq_same, he, hj]
        · simp [Pi.single_eq_of_ne hki]
    · exact ⟨0, by simp [hj], by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨f, hf, hff⟩ := hu
    obtain ⟨g, hg, hgg⟩ := hv
    exact ⟨f + g, by simp only [Pi.add_apply, add_smul, sum_add_distrib, hf, hg, map_add],
      fun i => by simp only [Pi.add_apply, add_smul, map_add, hff, hgg]⟩
  | smul a u _ hu =>
    obtain ⟨f, hf, hff⟩ := hu
    exact ⟨a • f, by simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hf, map_smul],
      fun i => by simp only [Pi.smul_apply, smul_assoc, map_smul, hff]⟩

theorem connected (C : Seed n) (T : Rows n q) (hn : 0 < n) (hq : q.Prime)
    (hcop : n.Coprime q) {w : Fin ((q - 1) * n.totient) → ℂ}
    (hw : ∀ i, T.Allowed (w i)) (hi : LinearIndependent ℚ w)
    (L : ℂ →ₗ[ℚ] ℂ) (h1 : L 1 = 1) (hc : ∀ i, Diagonal L (C.c i))
    (hd : ∀ i, Diagonal L (w i)) {x : ℂ} (hx : x ^ (n * q) = 1) : L x = x := by
  have hs {y : ℂ} (hy : y ^ (n * q) = 1) : y ∈ span ℚ (Set.range w) :=
    spans_roots (Nat.mul_pos hn hq.pos)
      (by rw [Fintype.card_fin, Nat.totient_mul hcop, Nat.totient_prime hq, Nat.mul_comm])
      (fun i => T.root (hw i)) hi hy
  apply fix_span L _ (hs hx)
  intro i
  obtain ⟨j, t, ht, he⟩ := hw i
  have ht' : t ^ (n * q) = 1 := by rw [pow_mul, ht, one_pow]
  obtain ⟨y, hy, hfix⟩ := T.split hw L hd (hs ht')
  let s : F n := ⟨-t, (F n).neg_mem (mem_F ht)⟩
  have hh : (∑ i, y i • T.a i) = ∑ i, s • T.a i := by
    rw [hy, C.fix hn L h1 hc ht, ← Finset.smul_sum, T.total, IntermediateField.smul_def,
      smul_eq_mul]
    change t = -t * -1
    simp
  have hs' : y j • T.a j = -w i := by
    rw [Fintype.linearIndependent_iffₛ.mp T.ind y (fun _ => s) hh j,
      IntermediateField.smul_def, smul_eq_mul, he]
    change -t * _ = _
    rw [neg_mul, mul_comm]
  have hh' := hfix j
  rwa [hs', map_neg, neg_inj] at hh'

end Unity.Variable.BasisCount
