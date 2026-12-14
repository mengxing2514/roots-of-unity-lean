import UniformCount.Trial

/-! Exchange rows and slots on a compatible cut. The anchor permutation
and the tag vector stay in their original worlds. -/

noncomputable section
open Finset
open scoped Classical

namespace UniformCount.Trial

variable {R K S G C B : Type}

abbrev BitDraw (R K S G C : Type) := World R K S G C × (R → Bit)

def Aligned (a : K) (dR : R → Prop) (dU : R × K → Prop)
    (w : World R K S G C) : Prop :=
  ∀ i, dR (src a w i) ↔ dU i

private def splicePerm (row slot : R → Prop) (p q : Equiv.Perm R)
    (hp : ∀ r, row (p r) ↔ slot r) (hq : ∀ r, row (q r) ↔ slot r) :
    Equiv.Perm R where
  toFun r := if slot r then q r else p r
  invFun r := if row r then q.symm r else p.symm r
  left_inv := by
    intro r
    by_cases h : slot r
    · simp [h, (hq r).mpr h]
    · simp [h, mt (hp r).mp h]
  right_inv := by
    intro r
    by_cases h : row r
    · have hh : slot (q.symm r) := (hq _).mp (by simpa using h)
      simp [h, hh]
    · have hh : ¬slot (p.symm r) := mt (hp _).mpr (by simpa using h)
      simp [h, hh]

variable {a : K} {dR : R → Prop} {dU : R × K → Prop}
  {u : World R K S G C} {v : World R K S G B}

private theorem Aligned.perm (hu : Aligned a dR dU u) (k : K) (r : R) :
    (k ≠ a ∧ dR (u.1.2.2 k r)) ↔ (k ≠ a ∧ dU (r,k)) := by
  by_cases h : k = a
  · simp [h]
  · simpa [h, src] using hu (r,k)

def spliceWorld (hu : Aligned a dR dU u) (hv : Aligned a dR dU v) :
    World R K S G C :=
  ((fun r => if dR r then v.1.1 r else u.1.1 r,
    fun r => if dR r then v.1.2.1 r else u.1.2.1 r,
    fun k => splicePerm (fun r => k ≠ a ∧ dR r) (fun r => k ≠ a ∧ dU (r,k))
      (u.1.2.2 k) (v.1.2.2 k) (hu.perm k) (hv.perm k)), u.2)

theorem spliceWorld_src (hu : Aligned a dR dU u) (hv : Aligned a dR dU v) (i : R × K) :
    src a (spliceWorld hu hv) i = if dU i then src a v i else src a u i := by
  rcases i with ⟨r,k⟩
  by_cases h : k = a
  · simp [src, h]
  · simp [src, h, spliceWorld, splicePerm]

theorem spliceWorld_aligned (hu : Aligned a dR dU u) (hv : Aligned a dR dU v) :
    Aligned a dR dU (spliceWorld hu hv) := by
  intro i
  rw [spliceWorld_src]
  by_cases h : dU i
  · rw [ite_eq_left h]
    exact hv i
  · rw [ite_eq_right h]
    exact hu i

theorem spliceWorld_twice (hu : Aligned a dR dU u) (hv : Aligned a dR dU v) :
    spliceWorld (spliceWorld_aligned hu hv) (spliceWorld_aligned hv hu) = u := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl
  · funext r
    by_cases h : dR r <;> simp [spliceWorld, h]
  · funext r
    by_cases h : dR r <;> simp [spliceWorld, h]
  · funext k
    apply Equiv.ext
    intro r
    by_cases hk : k = a <;> by_cases hi : dU (r,k) <;> simp [spliceWorld, splicePerm, hk, hi]

theorem spliceWorld_shuffled [Mul G] (z : S → K → G)
    (hu : Aligned a dR dU u) (hv : Aligned a dR dU v) (i : R × K) :
    shuffled a z (spliceWorld hu hv) i =
      if dU i then shuffled a z v i else shuffled a z u i := by
  unfold shuffled
  rw [spliceWorld_src]
  by_cases h : dU i
  · simp [h, spliceWorld, (hv i).mpr h]
  · simp [h, spliceWorld, mt (hu i).mp h]

theorem spliceWorld_obs [Mul G] (z : S → K → G)
    (hu : Aligned a dR dU u) (hv : Aligned a dR dU v)
    (hs : ∀ i, dU i → shuffled a z u i = shuffled a z v i)
    (ht : ∀ i, dU i → u.2 (src a v i) = tags a u i) :
    obs a z (spliceWorld hu hv) = obs a z u := by
  apply Prod.ext
  · funext i
    change shuffled a z (spliceWorld hu hv) i = shuffled a z u i
    rw [spliceWorld_shuffled]
    by_cases hi : dU i
    · simp [hi, hs i hi]
    · simp [hi]
  · funext i
    change u.2 (src a (spliceWorld hu hv) i) = tags a u i
    rw [spliceWorld_src]
    by_cases hi : dU i
    · rw [ite_eq_left hi]
      exact ht i hi
    · rw [ite_eq_right hi]
      rfl

variable {p : BitDraw R K S G C} {q : BitDraw R K S G B}

def spliceDraw (p : BitDraw R K S G C) (q : BitDraw R K S G B)
    (hp : Aligned a dR dU p.1) (hq : Aligned a dR dU q.1) : BitDraw R K S G C :=
  (spliceWorld hp hq, fun r => if dR r then q.2 r else p.2 r)

theorem spliceDraw_next (hp : Aligned a dR dU p.1) (hq : Aligned a dR dU q.1) (i : R × K) :
    next a (spliceDraw p q hp hq) i = if dU i then next a q i else next a p i := by
  change (if dR (src a (spliceWorld hp hq) i) then q.2 (src a (spliceWorld hp hq) i)
          else p.2 (src a (spliceWorld hp hq) i)) = _
  rw [spliceWorld_src]
  by_cases h : dU i
  · simp [h, (hq i).mpr h, next, expand]
  · simp [h, mt (hp i).mp h, next, expand]

theorem spliceDraw_twice (hp : Aligned a dR dU p.1) (hq : Aligned a dR dU q.1) :
    spliceDraw (spliceDraw p q hp hq) (spliceDraw q p hq hp)
      (spliceWorld_aligned hp hq) (spliceWorld_aligned hq hp) = p := by
  refine Prod.ext (spliceWorld_twice hp hq) ?_
  funext r
  by_cases h : dR r <;> simp [spliceDraw, h]

end UniformCount.Trial
