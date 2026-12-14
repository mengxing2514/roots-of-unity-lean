import UniformCount.Parts
import UniformCount.FiniteEntropy
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
All randomness is finite. Row names are supplied by the slots of the anchor
column. There is a spare permutation at the anchor, ignored in the observation.
The prefix labels may come from any finite alphabet.
-/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount
namespace Trial

abbrev Bit := ZMod 2
abbrev Word (j : ℕ) := Fin j → Bit
abbrev Base (R K S G : Type) := (R → S) × (R → G) × (K → Equiv.Perm R)
abbrev World (R K S G C : Type) := Base R K S G × (R → C)

variable {R K S G C : Type}

/-- The actual source row of slot i. -/
def src (a : K) (w : World R K S G C) (i : R × K) : R :=
  if i.2 = a then i.1 else w.1.2.2 i.2 i.1

@[simp] theorem src_anchor (a : K) (w : World R K S G C) (r : R) :
    src a w (r,a) = r := by simp [src]

def shuffled [Mul G] (a : K) (z : S → K → G) (w : World R K S G C) (i : R × K) : G :=
  w.1.2.1 (src a w i) * z (w.1.1 (src a w i)) i.2

def expand {D : Type} (a : K) (w : World R K S G C) (x : R → D) (i : R × K) : D :=
  x (src a w i)

def tags (a : K) (w : World R K S G C) : R × K → C := expand a w w.2

def obs [Mul G] (a : K) (z : S → K → G) (w : World R K S G C) :
    (R × K → G) × (R × K → C) :=
  (shuffled a z w, tags a w)

theorem prefix_eq_of_obs_eq [Mul G] (a : K) (z : S → K → G)
    {w w' : World R K S G C} (h : obs a z w = obs a z w') : w.2 = w'.2 := by
  funext r
  have e := congrFun (congrArg Prod.snd h) (r,a)
  simpa only [obs,tags,expand,src_anchor] using e

def extend (p : World R K S G C × (R → Bit)) :
    World R K S G (C × Bit) :=
  (p.1.1, fun r => (p.1.2 r,p.2 r))

def next (a : K) (p : World R K S G C × (R → Bit)) : R × K → Bit :=
  expand a p.1 p.2

variable [Fintype R] [Fintype K] [Fintype S] [Fintype G] [Fintype C]

def prior [Mul G] (a : K) (z : S → K → G) (w : World R K S G C) :
    Finset (World R K S G C) :=
  cell univ (obs a z) w

def newEnt [Mul G] (R : Type) [Fintype R] (C : Type) [Fintype C]
    (a : K) (z : S → K → G) : ℝ :=
  cond (univ : Finset (World R K S G C × (R → Bit))) (next a)
    (fun p => obs a z p.1)

def slotCount (R K : Type) [Fintype R] [Fintype K] : ℝ :=
  (Fintype.card R : ℝ) * Fintype.card K

def rate [Mul G] (R : Type) [Fintype R] (a : K) (z : S → K → G) (j : ℕ) : ℝ :=
  (newEnt R (Word j) a z - Fintype.card R) / slotCount R K

end Trial
end UniformCount
