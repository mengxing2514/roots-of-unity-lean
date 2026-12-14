module

public import UnityRelations.RationalBasesConnected

/-!
The ordered independent family can be read back at known positions.
Appending the seed and one fixes the common order and normalization.
-/

@[expose] public section
noncomputable section

namespace Unity.Variable.BasisCount

variable {n q k b : ℕ}

structure Full (C : Seed n) (T : Rows n q) (z : Fin k → ℂ) : Prop where
  inj : Function.Injective z
  one : 1 ∈ Set.range z
  norm : Normalized z
  roots : ∀ i, z i ^ (n * q) = 1
  anchor : ∀ i, C.c i ∈ Set.range z
  rows : ∃ w : Fin ((q - 1) * n.totient) → ℂ, (∀ i, T.Allowed (w i)) ∧
    LinearIndependent ℚ w ∧ ∀ i, w i ∈ Set.range z

theorem Full.single {P : Set ℕ} {C : Seed n} {T : Rows n q} {z : Fin k → ℂ}
    (H : Full C T z) (hk : 1 < k) (hn : 0 < n) (hq : q.Prime) (hcop : n.Coprime q)
    (hP : ∀ p : ℕ, p.Prime → p ∣ n * q → p ∈ P) : z ∈ Single P k (n * q) := by
  obtain ⟨w, hw, hi, hz⟩ := H.rows
  have hm := Nat.mul_pos hn hq.pos
  refine ⟨⟨H.norm, fun i => ⟨_, hm, H.roots i, hP⟩, ?_⟩, H.inj, hm, H.roots, ?_⟩
  · apply witness hk (fun i => nz_pow hm (H.roots i)) H.one
    intro L h1 hd i
    have hall {x : ℂ} (hx : x ∈ Set.range z) : Diagonal L x := by
      obtain ⟨j, rfl⟩ := hx
      exact hd j
    exact connected C T hn hq hcop hw hi L h1 (fun j => hall (H.anchor j))
      (fun j => hall (hz j)) (H.roots i)
  · intro l hl
    have hall {x : ℂ} (hx : x ∈ Set.range z) : x ^ l = 1 := by
      obtain ⟨j, rfl⟩ := hx
      exact hl j
    have hd := Nat.totient_pos.mpr hn
    let i : Fin n.totient := ⟨0, hd⟩
    let j : Fin ((q - 1) * n.totient) := ⟨0, Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) hd⟩
    exact hcop.mul_dvd_of_dvd_of_dvd ((C.prim i).dvd_of_pow_eq_one l (hall (H.anchor i)))
      (T.order hcop (hw j) (hall (hz j)))

def assemble (C : Seed n) (w : Fin b → ℂ) : Fin (b + n.totient + 1) → ℂ :=
  Fin.snoc (Fin.append w C.c) 1

theorem read_rows (C : Seed n) (w : Fin b → ℂ) (j : Fin b) :
    assemble C w (j.castAdd n.totient).castSucc = w j := by
  simp [assemble]

theorem assemble_injective (C : Seed n) : Function.Injective (assemble (b := b) C) := by
  intro w v h
  funext i
  rw [← read_rows C w i, ← read_rows C v i, h]

theorem assembled (C : Seed n) (T : Rows n q)
    (hn : 1 < n) (hq : q.Prime) (hcop : n.Coprime q)
    {w : Fin ((q - 1) * n.totient) → ℂ} (hw : ∀ i, T.Allowed (w i))
    (hi : LinearIndependent ℚ w) : Full C T (assemble C w) := by
  let b := (q - 1) * n.totient
  have hdis (i) : w i ^ n ≠ 1 := fun h =>
    hq.coprime_iff_not_dvd.mp hcop.symm (T.order hcop (hw i) h)
  have hcross (i j) : w i ≠ C.c j := fun h => hdis i (h ▸ (C.prim j).pow_eq_one)
  have h1 : 1 ∉ Set.range (Fin.append w C.c) := by
    rintro ⟨i, he⟩
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at he
      exact hdis j (by rw [he, one_pow])
    | right j =>
      rw [Fin.append_right] at he
      exact (C.prim j).ne_one hn he
  refine ⟨Fin.snoc_injective_of_injective
    (Fin.append_injective_iff.mpr ⟨hi.injective, C.ind.injective, hcross⟩) h1,
    ⟨Fin.last _, Fin.snoc_last ..⟩, ?_, ?_, ?_, ⟨w, hw, hi, fun i => ⟨_, read_rows C w i⟩⟩⟩
  · intro i h
    have he : i = Fin.last (b + n.totient) := Fin.ext (Nat.succ.inj h)
    rw [he]
    exact Fin.snoc_last ..
  · intro i
    unfold assemble
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last, one_pow]
    | cast j =>
      rw [Fin.snoc_castSucc]
      cases j using Fin.addCases with
      | left l => rw [Fin.append_left]; exact T.root (hw l)
      | right l => rw [Fin.append_right, pow_mul, (C.prim l).pow_eq_one, one_pow]
  · intro i
    exact ⟨(Fin.natAdd b i).castSucc, by rw [assemble, Fin.snoc_castSucc, Fin.append_right]⟩

theorem Full.prepend {C : Seed n} {T : Rows n q} {z : Fin k → ℂ}
    (H : Full C T z) {x : ℂ} (hx : x ^ (n * q) = 1) (hn : x ∉ Set.range z) :
    Full C T (Fin.cons x z : Fin (k + 1) → ℂ) := by
  have hs : Set.range z ⊆ Set.range (Fin.cons x z : Fin (k + 1) → ℂ) := by
    rw [Fin.range_cons]
    exact Set.subset_insert _ _
  obtain ⟨w, hw, hi, hz⟩ := H.rows
  refine ⟨Fin.cons_injective_of_injective hn H.inj, hs H.one, ?_, ?_,
    fun i => hs (H.anchor i), ⟨w, hw, hi, fun i => hs (hz i)⟩⟩
  · intro i h
    cases i using Fin.cases with
    | zero =>
      obtain ⟨j, _⟩ := H.one
      have he : 0 = k := Nat.succ.inj h
      exact (Nat.not_lt_zero j.val (he.symm ▸ j.isLt)).elim
    | succ j => rw [Fin.cons_succ]; exact H.norm j (Nat.succ.inj h)
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => rw [Fin.cons_succ]; exact H.roots j

end Unity.Variable.BasisCount
