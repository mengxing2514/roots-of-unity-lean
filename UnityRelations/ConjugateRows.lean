module

public import UnityRelations.ConjugateRowsMinor
public import UnityRelations.ConjugateRowsPrepare

/-!
## Balanced bases of conjugate rows

The embeddings are a basis over the cyclotomic field of its rational
endomorphisms. Restricting them to the prescribed columns gives one
invertible minor. Its translates are conjugates of that same minor.
-/

@[expose] public section
noncomputable section

namespace Unity.ConjugateRows
open Unity.FieldAxes Module Finset

variable {m r : ℕ} [NeZero m]

/-- The columns may be given in any rationally independent order. Each row
index belongs to exactly `r` of the translated bases, with multiplicity. -/
theorem balanced (x : Fin r → F m) (hx : LinearIndependent ℚ x) :
    ∃ e : (ZMod m)ˣ → Fin r ↪ (ZMod m)ˣ,
      (∀ b, ((matrix x).submatrix (e b) id).det ≠ 0) ∧
      ∀ j, (univ.filter (fun b => j ∈ univ.image (e b))).card = Fintype.card (Fin r) := by
  let _ : Module.Finite ℚ (F m) := Module.finite_of_finrank_pos
    (by rw [finrank_F (NeZero.pos m)]; exact Nat.totient_pos.mpr (NeZero.pos m))
  let f := fun a : (ZMod m)ˣ => (sigma a).toAlgHom
  have hf : Function.Injective f := fun _ _ h =>
    (aut m).injective (AlgEquiv.coe_toAlgHom_injective h)
  have hc : Fintype.card (ZMod m)ˣ = finrank ℚ (F m) := by
    rw [ZMod.card_units_eq_totient, finrank_F (NeZero.pos m)]
  obtain ⟨e, hdet⟩ := minor hf hc hx
  let E : (ZMod m)ˣ → Fin r ↪ (ZMod m)ˣ :=
    fun b => ⟨fun i => b * e i, fun _ _ h => e.injective (mul_left_cancel h)⟩
  refine ⟨E, ?_, translate_count e⟩
  intro b
  let A : Matrix (Fin r) (Fin r) (F m) := Matrix.of fun i j => f (e i) (x j)
  let φ : F m →+* ℂ := (algebraMap (F m) ℂ).comp (sigma b).toRingEquiv.toRingHom
  have he : (matrix x).submatrix (E b) id = φ.mapMatrix A := by
    ext i j
    change (sigma (b * e i) (x j) : ℂ) = (sigma b (sigma (e i) (x j)) : ℂ)
    rw [sigma_mul]
  rw [he, ← RingHom.map_det]
  exact fun h => hdet (φ.injective (h.trans (map_zero φ).symm))

end Unity.ConjugateRows
