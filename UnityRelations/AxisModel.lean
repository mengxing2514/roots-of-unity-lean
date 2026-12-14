module

public import UnityRelations.AxisModelBasic
public import UnityRelations.AxisModelPerm
public import UnityRelations.AxisMass

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model

open Unity.HeavyRows Unity.MomentInsertion
open scoped Classical

variable (M : Model)

/-- The zero point recursion holds for every natural length. Both
sides become one as soon as the list contains a zero length. -/
theorem zeroMass_cons (B : List ℕ) (p : ℕ) :
    M.zeroMass (p :: B) = M.zeroMass B ^ p * (1 + M.energy B p) := by
  cases p with
  | zero => simp [zeroMass, energy]
  | succ d =>
    by_cases hb : 0 ∈ B
    · simp [zeroMass, energy, hb]
    · rw [M.zeroMass_eq (by simp [hb] : 0 ∉ d.succ :: B), M.zeroMass_eq hb,
        M.energy_eq hb (Nat.succ_pos d)]
      exact axis_F_zero _ (M.run B).t_nonneg (M.run B).t_lt_one d

theorem zeroMass_append (B : List ℕ) (p : ℕ) :
    M.zeroMass (B ++ [p]) = M.zeroMass B ^ p * (1 + M.energy B p) := by
  rw [M.zeroMass_reorder (List.perm_append_comm (l₁ := B) (l₂ := [p]))]
  exact M.zeroMass_cons B p

/-- The concrete moments attached to a signed geometric model. -/
def moments : Moments where
  F := M.zeroMass
  E := M.energy
  positive := M.zeroMass_pos
  nonneg := M.energy_nonneg
  reorder := M.zeroMass_reorder
  append := M.zeroMass_append

theorem moments_F {B : List ℕ} (hB : 0 ∉ B) :
    M.moments.F B = F (M.run B).a (M.run B).t 0 :=
  M.zeroMass_eq hB

theorem moments_E {B : List ℕ} {p : ℕ} (hB : 0 ∉ B) (hp : 0 < p) :
    M.moments.E B p = moment (M.run B).f p :=
  M.energy_eq hB hp

theorem step_f (d : ℕ) (y : Fin d → M.G) :
    (M.step d).f y = R M.f y / (1 + moment M.f (d + 1)) :=
  axis_f M.a M.t_nonneg M.t_lt_one y

theorem run_cons_f (B : List ℕ) (d : ℕ) (y : Fin d → (M.run B).G) :
    (M.run ((d + 1) :: B)).f y = R (M.run B).f y / (1 + moment (M.run B).f (d + 1)) :=
  (M.run B).step_f d y

end Unity.Correlation.Model
end
