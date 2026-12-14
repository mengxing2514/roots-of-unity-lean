module

public import UnityRelations.EntropyGainProduct
public import UnityRelations.EntropyGainMass
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Construction of the least exponential rate for symmetric sections.
Translation domination converts a bound at the origin into a bound on an
arbitrary finite affine section, and projection handles all powers. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Pointwise

namespace Unity.EntropyGain

variable {G : Type*} [AddCommGroup G] {ℓ : G → ℝ} {r : ℕ} {a : ℝ}

def factor (ℓ : G → ℝ) (r : ℕ) (x : G) : ℝ := Real.exp (-(r : ℝ) * ℓ x)

def SymmetricMass (ℓ : G → ℝ) (r : ℕ) (a : ℝ) : Prop :=
  ∀ S : Finset G, Symmetric S → partition S ℓ r ≤ Real.exp (a * dimension S)

def OriginMass (ℓ : G → ℝ) (r : ℕ) (a : ℝ) : Prop :=
  ∀ V : Submodule ℤ G, (∑' x : V, factor ℓ r x) ≤ Real.exp (a * Module.finrank ℤ V)

/-- Summability and domination on translates, to be instantiated by the
correlation estimates on the weight. -/
structure ShiftControl (ℓ : G → ℝ) : Prop where
  summable : ∀ r, 1 ≤ r → Summable (factor ℓ r)
  shift : ∀ r, 1 ≤ r → ∀ (V : Submodule ℤ G) (y : G),
    (∑' x : V, factor ℓ r (y + x)) ≤ ∑' x : V, factor ℓ r x

/-- Place a translated copy of the finite section in its direction module. -/
theorem origin_to_single (ctrl : ShiftControl ℓ) (hr : 1 ≤ r) (hm : OriginMass ℓ r a)
    (S : Finset G) : partition S ℓ r ≤ Real.exp (a * dimension S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa [partition] using (Real.exp_pos (a * dimension (∅ : Finset G))).le
  let V := vectorSpan ℤ (S : Set G)
  let u (x : S) : V := ⟨x.val - y, vsub_mem_vectorSpan ℤ (s := (S : Set G)) x.property hy⟩
  have hi : Function.Injective u := by
    intro x z e
    have heq : x.val - y = z.val - y := congrArg Subtype.val e
    exact Subtype.ext (sub_left_inj.mp heq)
  have hj : Function.Injective (fun v : V => y + (v : G)) := by
    intro z z' he
    exact Subtype.ext (add_left_cancel he)
  have hsum : Summable (fun v : V => factor ℓ r (y + (v : G))) :=
    (ctrl.summable r hr).comp_injective hj
  calc
    _ = ∑ v ∈ S.attach.image u, factor ℓ r (y + (v : G)) := by
      rw [sum_image hi.injOn]
      have he (x : S) : y + (u x : G) = x.val := by
        change y + (x.val - y) = x.val
        simp
      simp only [he]
      exact (sum_attach S (factor ℓ r)).symm
    _ ≤ ∑' v : V, factor ℓ r (y + (v : G)) := hsum.sum_le_tsum _
      (fun _ _ => (Real.exp_pos _).le)
    _ ≤ ∑' v : V, factor ℓ r v := ctrl.shift r hr V y
    _ ≤ _ := hm V

/-- Symmetrize each partial sum in the submodule without increasing the
ambient rank. No attainment of the maximal rate is needed. -/
theorem SymmetricMass.origin [Module.Finite ℤ G] (h : SymmetricMass ℓ r a)
    (ha : 0 ≤ a) : OriginMass ℓ r a := by
  classical
  intro V
  apply Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le)
  intro B
  let S := B.image (fun x : V => (x : G))
  let T := S ∪ S.image (fun x => -x)
  have hs : Symmetric T := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union.mpr (Or.inr (mem_image_of_mem _ h))
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      simpa only [neg_neg] using (mem_union.mpr (Or.inl hy) : y ∈ T)
  have sub (x : G) (hx : x ∈ S) : x ∈ V := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have subT (x : G) (hx : x ∈ T) : x ∈ V := by
    rcases mem_union.mp hx with h | h
    · exact sub x h
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact V.neg_mem (sub y hy)
  have hdir : vectorSpan ℤ (T : Set G) ≤ V := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact V.sub_mem (subT x hx) (subT y hy)
  have hdim : dimension T ≤ Module.finrank ℤ V := Submodule.finrank_mono hdir
  calc
    _ = ∑ x ∈ S, factor ℓ r x := by
      unfold S
      rw [sum_image Subtype.val_injective.injOn]
      rfl
    _ ≤ ∑ x ∈ T, factor ℓ r x :=
      sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ Real.exp (a * dimension T) := h T hs
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdim) ha)

def rate (ℓ : G → ℝ) (r : ℕ) : ℝ := sInf {a | 0 ≤ a ∧ SymmetricMass ℓ r a}

theorem rate_le (ha : 0 ≤ a) (h : SymmetricMass ℓ r a) : rate ℓ r ≤ a :=
  csInf_le (s := {c | 0 ≤ c ∧ SymmetricMass ℓ r c})
    ⟨0, fun _ hc => hc.1⟩ ⟨ha, h⟩

theorem rate_is_bound (ha : 0 ≤ a) (h : SymmetricMass ℓ r a) :
    0 ≤ rate ℓ r ∧ SymmetricMass ℓ r (rate ℓ r) := by
  have hn : {c | 0 ≤ c ∧ SymmetricMass ℓ r c}.Nonempty := ⟨a, ha, h⟩
  refine ⟨le_csInf hn (fun _ hc => hc.1), ?_⟩
  intro S sym
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa [partition] using (Real.exp_pos (rate ℓ r * dimension (∅ : Finset G))).le
  by_cases hd : dimension S = 0
  · simpa [hd] using h S sym
  have hd' : 0 < (dimension S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [← Real.log_le_iff_le_exp (partition_pos hs ℓ r), ← div_le_iff₀ hd']
  refine le_csInf hn fun c hc => ?_
  rw [div_le_iff₀ hd', Real.log_le_iff_le_exp (partition_pos hs ℓ r)]
  exact hc.2 S sym

theorem SymmetricMass.higher (h : SymmetricMass ℓ 1 a) (hs : Energy ℓ)
    (hr : 1 ≤ r) : SymmetricMass ℓ r a := by
  intro S sym
  refine le_trans ?_ (h S sym)
  unfold partition
  exact sum_le_sum fun x _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hr)) (hs.nonneg x))

theorem profile_of_symmetric [Module.Finite ℤ G] (ctrl : ShiftControl ℓ)
    (hs : Energy ℓ) (ha : 0 ≤ a) (h : SymmetricMass ℓ 1 a) :
    Profile ℓ (rate ℓ) where
  nonneg _ hr := (rate_is_bound ha (h.higher hs hr)).1
  affine _ hr := by
    obtain ⟨hb, hm⟩ := rate_is_bound ha (h.higher hs hr)
    exact affineMass_of_single hb (origin_to_single ctrl hr (hm.origin hb))
  least _ _ _ hc bound := rate_le hc bound

end Unity.EntropyGain
