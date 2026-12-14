module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Balancing and counting finite records

At the chosen density, a record is encoded injectively by its leaf label
or by its two children, an auxiliary choice for the left child and a rotation.
The available auxiliary choices may depend on the entire left record.
Some descriptions may be inadmissible, including those exceeding the size
limit. An upper estimate may sum over the whole space of descriptions.

The external analytic inputs are a reciprocal fixed point, the local sum
over rotations and a lower mass bound for the records of each solution.
-/

namespace Unity.RecordMass
open Finset
noncomputable section

variable {Ω R G : Type*} {Λ : R → Type*} {k : ℕ}

/-- Uniform mean on the embedding set. -/
def mean [Fintype Ω] (f : Ω → ℝ) : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ x, f x

private theorem mean_const [Fintype Ω] [Nonempty Ω] (b : ℝ) :
    mean (fun _ : Ω => b) = b := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  rw [mean,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

private theorem mean_add [Fintype Ω] (f g : Ω → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean,sum_add_distrib,mul_add]

private theorem mean_scale [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  rw [mean,mean,← mul_sum,mul_left_comm]

private theorem mean_sum [Fintype Ω] {I : Type*} [Fintype I] (f : I → Ω → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  unfold mean
  rw [sum_comm,mul_sum]

private theorem mean_mono [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

/-- A complete description of the root. The left record determines the
type of the discrete auxiliary choice, before the rotation is specified. -/
abbrev Slot (R G : Type*) (Λ : R → Type*) (k : ℕ) :=
  Fin k ⊕ (Σ t : R, R × Λ t × G)

def slotMass (m : R → ℝ) (z : ℝ) (π : ∀ t, Λ t → ℝ)
    (w : ∀ t : R, R → Λ t → G → ℝ) : Slot R G Λ k → ℝ
  | .inl _ => z
  | .inr ⟨t,u,a,h⟩ => m t * m u * (π t a * w t u a h)

/-- The finite records, evaluated at a single parameter value. Zero
outputs have the designated placeholder density, and illegal merges can
be omitted from the image of the root description. -/
structure Records (Ω R G : Type*) (Λ : R → Type*) [Fintype Ω]
    [∀ t, Fintype (Λ t)] (k : ℕ) where
  mass : R → ℝ
  z : ℝ
  prior : ∀ t, Λ t → ℝ
  rotation : ∀ t : R, R → Λ t → G → ℝ
  output : R → Ω → ℝ
  test : ∀ t, Λ t → Ω → ℝ
  base : Ω → ℝ
  root : R ↪ Slot R G Λ k
  leaves : ∀ i : Fin k, ∃ t, root t = .inl i
  rule : ∀ t, mass t = slotMass mass z prior rotation (root t)
  mass_nonneg : ∀ t, 0 ≤ mass t
  z_pos : 0 < z
  prior_nonneg : ∀ t a, 0 ≤ prior t a
  prior_budget : ∀ t, ∑ a, prior t a ≤ 1
  rotation_nonneg : ∀ t u a h, 0 ≤ rotation t u a h
  output_nonneg : ∀ t x, 0 ≤ output t x
  test_nonneg : ∀ t a x, 0 ≤ test t a x
  base_nonneg : ∀ x, 0 ≤ base x
  output_mean : ∀ t, mean (output t) = 1
  test_mean : ∀ t a, mean (test t a) = 1
  base_mean : mean base = 1

variable [Fintype Ω] [∀ t, Fintype (Λ t)] (f : Records Ω R G Λ k)

def tested (t : R) (x : Ω) : ℝ := ∑ a, f.prior t a * f.test t a x

/-- Half the output, half the prior average with unused mass filled in. -/
def density (t : R) (x : Ω) : ℝ :=
  (1/2 : ℝ) * (f.output t x + (tested f t x + (1 - ∑ a, f.prior t a) * f.base x))

theorem density_mean (t : R) : mean (density f t) = 1 := by
  have ht : mean (tested f t) = ∑ a, f.prior t a := by
    unfold tested
    rw [mean_sum (fun a x => f.prior t a * f.test t a x)]
    simp only [mean_scale,f.test_mean,mul_one]
  unfold density
  rw [mean_scale,mean_add,mean_add,mean_scale,f.output_mean,ht,f.base_mean]
  ring

private theorem tested_nonneg (t : R) (x : Ω) : 0 ≤ tested f t x :=
  sum_nonneg fun a _ => mul_nonneg (f.prior_nonneg t a) (f.test_nonneg t a x)

/-- Pointwise domination keeps both roles of a child in the same density. -/
theorem density_controls (t : R) (x : Ω) :
    f.output t x ≤ 2 * density f t x ∧ tested f t x ≤ 2 * density f t x := by
  have hpad := mul_nonneg (sub_nonneg.mpr (f.prior_budget t)) (f.base_nonneg x)
  have ho := f.output_nonneg t x
  have ht := tested_nonneg f t x
  unfold density
  constructor <;> linarith

variable [Fintype R]

def potential (V : R → Ω → ℝ) (x : Ω) : ℝ := ∑ t, f.mass t * V t x

/-- Data supplied by the fixed point theorem after prescribing the total
mass. Uniformity of the weighted density is a conclusion. -/
structure FixedPoint (ξ : ℝ) (D : Ω → ℝ) (V : R → Ω → ℝ) : Prop where
  positive : 0 < ξ
  total : ∑ t, f.mass t = ξ
  V_pos : ∀ t x, 0 < V t x
  factor : ∀ t x, density f t x = D x * V t x
  fixed : ∀ x, D x = (potential f V x)⁻¹ / mean (fun y => (potential f V y)⁻¹)

variable {ξ : ℝ} {D : Ω → ℝ} {V : R → Ω → ℝ}

/-- The reciprocal fixed point balances the entire collection, coordinate
by coordinate. Its constant is recovered by averaging the actual records. -/
theorem balance [Nonempty Ω] (h : FixedPoint f ξ D V) :
    (∀ x, 0 < D x) ∧ ∀ x, (∑ t, f.mass t * density f t x) = ξ := by
  have hsome : ∃ t, 0 < f.mass t := by
    by_contra! hn
    have hz : (∑ t, f.mass t) ≤ 0 := sum_nonpos fun t _ => hn t
    exact h.positive.not_ge (h.total ▸ hz)
  obtain ⟨t,ht⟩ := hsome
  have hp (x : Ω) : 0 < potential f V x :=
    sum_pos' (fun u _ => mul_nonneg (f.mass_nonneg u) (h.V_pos u x).le)
      ⟨t,mem_univ _,mul_pos ht (h.V_pos t x)⟩
  let N := mean (fun y => (potential f V y)⁻¹)
  have hn : 0 < N :=
    mul_pos (by positivity) (sum_pos (fun y _ => inv_pos.mpr (hp y)) univ_nonempty)
  have hc (x : Ω) : (∑ u, f.mass u * density f u x) = 1 / N := by
    calc
      _ = D x * potential f V x := by
        unfold potential
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by rw [h.factor,mul_left_comm]
      _ = _ := by
        rw [h.fixed,div_mul_eq_mul_div,inv_mul_cancel₀ (hp x).ne']
  have he : 1 / N = ξ := by
    calc
      _ = mean (fun _ : Ω => 1 / N) := (mean_const _).symm
      _ = mean (fun x => ∑ u, f.mass u * density f u x) := by
        exact congrArg mean (funext fun x => (hc x).symm)
      _ = _ := by
        rw [mean_sum (fun u x => f.mass u * density f u x)]
        simp only [mean_scale,density_mean,mul_one,h.total]
  exact ⟨fun x => by rw [h.fixed]; exact div_pos (inv_pos.mpr (hp x)) hn,
    fun x => (hc x).trans he⟩

/-- The double sum over the two children is the mean of the square
of the balanced density. -/
theorem pair_sum [Nonempty Ω] (h : FixedPoint f ξ D V) :
    (∑ t, ∑ u, f.mass t * f.mass u * mean (fun x => density f t x * density f u x)) =
      ξ ^ 2 := by
  have hb := (balance f h).2
  let b := fun t u x => f.mass t * f.mass u * (density f t x * density f u x)
  have he (x : Ω) : (∑ t, ∑ u, b t u x) = ξ ^ 2 := by
    rw [← hb x,pow_two,sum_mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    unfold b
    ring
  calc
    _ = mean (fun x => ∑ t, ∑ u, b t u x) := by
      rw [mean_sum (fun t x => ∑ u, b t u x)]
      refine sum_congr rfl fun t _ => ?_
      rw [mean_sum (b t)]
      exact sum_congr rfl fun u _ => (mean_scale (f.mass t * f.mass u) _).symm
    _ = _ := by simp only [he,mean_const]

variable [Fintype G]

/-- The Fourier estimate applies separately at each auxiliary choice. -/
def LocalBound (B : ℝ) : Prop :=
  ∀ t u a, (∑ h, f.rotation t u a h) ≤
    B * mean (fun x => f.test t a x * f.output u x)

omit [Fintype R] in
/-- Sum first over rotations, then over auxiliary choices. The factor
four comes from the two halves in the definition of the density. -/
theorem merge_bound {B : ℝ} (hB : 0 ≤ B) (hw : LocalBound f B) (t u : R) :
    (∑ a, f.prior t a * ∑ h, f.rotation t u a h) ≤
      4 * B * mean (fun x => density f t x * density f u x) := by
  have he : (fun x => tested f t x * f.output u x) =
      (fun x => ∑ a, f.prior t a * (f.test t a x * f.output u x)) := by
    funext x
    simp only [tested,sum_mul,mul_assoc]
  calc
    _ ≤ ∑ a, f.prior t a * (B * mean (fun x => f.test t a x * f.output u x)) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hw t u a) (f.prior_nonneg t a)
    _ = B * mean (fun x => tested f t x * f.output u x) := by
      rw [he,mean_sum (fun a x => f.prior t a * (f.test t a x * f.output u x)),mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mean_scale,mul_left_comm]
    _ ≤ B * mean (fun x => 4 * (density f t x * density f u x)) := by
      refine mul_le_mul_of_nonneg_left (mean_mono fun x => ?_) hB
      have ht := (density_controls f t x).2
      have hu := (density_controls f u x).1
      calc
        _ ≤ 2 * density f t x * (2 * density f u x) :=
          mul_le_mul ht hu (f.output_nonneg u x) ((tested_nonneg f t x).trans ht)
        _ = _ := by ring
    _ = _ := by rw [mean_scale]; ring

private theorem sum_embedding {A B : Type*} [Fintype A] [Fintype B] (e : A ↪ B)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) : (∑ a, w (e a)) ≤ ∑ b, w b := by
  classical
  rw [← sum_image e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hw b

omit [Fintype G] in
/-- Every label actually occurs as a single leaf. -/
theorem leaf_lower : (k : ℝ) * f.z ≤ ∑ t, f.mass t := by
  choose leaf hleaf using f.leaves
  have hi : Function.Injective leaf := by
    intro i j h
    exact Sum.inl.inj ((hleaf i).symm.trans ((congrArg f.root h).trans (hleaf j)))
  have he (i : Fin k) : f.mass (leaf i) = f.z := by rw [f.rule,hleaf]; rfl
  have hl := sum_embedding ⟨leaf,hi⟩ f.mass f.mass_nonneg
  change (∑ i, f.mass (leaf i)) ≤ _ at hl
  simpa only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hl

/-- Count each actual record once using its root description, then
allow all pairs of children, even the ones excluded by the size limit. -/
theorem root_sum :
    (∑ t, f.mass t) ≤ (k : ℝ) * f.z +
      ∑ t, ∑ u, f.mass t * f.mass u * (∑ a, f.prior t a * ∑ h, f.rotation t u a h) := by
  let w : Slot R G Λ k → ℝ := slotMass f.mass f.z f.prior f.rotation
  have hw (s : Slot R G Λ k) : 0 ≤ w s := by
    rcases s with i | ⟨t,u,a,h⟩
    · exact f.z_pos.le
    · exact mul_nonneg (mul_nonneg (f.mass_nonneg t) (f.mass_nonneg u))
        (mul_nonneg (f.prior_nonneg t a) (f.rotation_nonneg t u a h))
  calc
    _ = ∑ t, w (f.root t) := sum_congr rfl fun t _ => f.rule t
    _ ≤ ∑ s, w s := sum_embedding f.root w hw
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      simp only [w,slotMass,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_sum]

/-- The full quadratic mass bound, with an explicit factor of four
for the output and test densities. -/
theorem mass_bounds [Nonempty Ω] (h : FixedPoint f ξ D V)
    {B : ℝ} (hB : 0 ≤ B) (hw : LocalBound f B) :
    (k : ℝ) * f.z ≤ ξ ∧ ξ ≤ (k : ℝ) * f.z + 4 * B * ξ ^ 2 := by
  refine ⟨(leaf_lower f).trans_eq h.total,?_⟩
  calc
    ξ = ∑ t, f.mass t := h.total.symm
    _ ≤ _ := root_sum f
    _ ≤ (k : ℝ) * f.z + 4 * B *
        (∑ t, ∑ u, f.mass t * f.mass u * mean (fun x => density f t x * density f u x)) := by
      apply add_le_add_right
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [mul_left_comm (4 * B)]
      exact mul_le_mul_of_nonneg_left (merge_bound f hB hw t u)
        (mul_nonneg (f.mass_nonneg t) (f.mass_nonneg u))
    _ = _ := by rw [pair_sum f h]

omit [Fintype G] in
/-- The balanced sum also controls every individual output and every
selected test. A term of an interpolation with coefficient at least
one half has density at most twice the interpolated test density. -/
theorem subtree_controls [Nonempty Ω] (h : FixedPoint f ξ D V) (t : R) (x : Ω) :
    f.mass t * f.output t x ≤ 2 * ξ ∧
      ∀ a : Λ t, ∀ q : ℝ, q ≤ 2 * f.test t a x →
        f.mass t * f.prior t a * q ≤ 4 * ξ := by
  have hd (u : R) : 0 ≤ density f u x := by
    have := (density_controls f u x).1
    linarith [f.output_nonneg u x]
  have hm : f.mass t * density f t x ≤ ξ := by
    rw [← (balance f h).2 x]
    exact single_le_sum (fun u _ => mul_nonneg (f.mass_nonneg u) (hd u)) (mem_univ _)
  have ho := mul_le_mul_of_nonneg_left (density_controls f t x).1 (f.mass_nonneg t)
  refine ⟨by linarith,?_⟩
  intro a q hq
  have hp : f.prior t a * f.test t a x ≤ tested f t x :=
    single_le_sum (fun b _ => mul_nonneg (f.prior_nonneg t b) (f.test_nonneg t b x))
      (mem_univ a)
  have ha := mul_le_mul_of_nonneg_left (hp.trans (density_controls f t x).2) (f.mass_nonneg t)
  have hb := mul_le_mul_of_nonneg_left hq (mul_nonneg (f.mass_nonneg t) (f.prior_nonneg t a))
  linarith

omit [Fintype G] in
/-- A record cannot pay for two different solutions. This estimate
allows any finite sample, including the empty sample. -/
theorem disjoint_mass {A : Type*} [Fintype A] (sets : A → Finset R)
    (hd : ∀ i j, i ≠ j → Disjoint (sets i) (sets j)) {b : ℝ}
    (hl : ∀ i, b ≤ ∑ t ∈ sets i, f.mass t) :
    (Fintype.card A : ℝ) * b ≤ ∑ t, f.mass t := by
  classical
  have hdis : (↑(univ : Finset A) : Set A).PairwiseDisjoint sets :=
    fun i _ j _ hij => hd i j hij
  calc
    _ = ∑ _i : A, b := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ i, ∑ t ∈ sets i, f.mass t := sum_le_sum fun i _ => hl i
    _ = ∑ t ∈ univ.biUnion sets, f.mass t := (sum_biUnion hdis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => f.mass_nonneg t

/-- Finite counting principle. The rotation constant is C times the
prime product P, and the prescribed total mass is η / P. A lower
bound for each disjoint set of complete records yields both the
direct power estimate and its factorial form. -/
theorem solution_count [Nonempty Ω] {A : Type*} [Fintype A] {P C η E : ℝ}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hη : 0 < η) (hη' : η ≤ 1)
    (hsmall : 8 * C * η ≤ 1)
    (h : FixedPoint f (η / P) D V) (hw : LocalBound f (C * P))
    (sets : A → Finset R) (hd : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (hl : ∀ i, f.z ^ k * Real.exp (-E * k) ≤ ∑ t ∈ sets i, f.mass t) :
    (Fintype.card A : ℝ) ≤ (2 * Real.exp E / η * k * P) ^ k ∧
    (Fintype.card A : ℝ) ≤ (k.factorial : ℝ) * (2 * Real.exp 1 * Real.exp E / η * P) ^ k := by
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hb := (mass_bounds f h (mul_nonneg hC hp.le) hw).2
  have hquad : 4 * (C * P) * (η / P) ^ 2 ≤ (η / P) / 2 := by
    calc
      _ = (8 * C * η) * (η / P) / 2 := by field_simp; ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsmall h.positive.le]
  have hz : (η / P) / 2 ≤ (k : ℝ) * f.z := by linarith
  have hinv : 1 ≤ 2 / η * k * P * f.z := by
    calc
      (1 : ℝ) = 2 * P / η * ((η / P) / 2) := by field_simp
      _ ≤ 2 * P / η * ((k : ℝ) * f.z) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  let X := 2 * Real.exp E / η * k * P
  let b := f.z ^ k * Real.exp (-E * k)
  have hx : 0 ≤ X := by unfold X; positivity
  have he : 1 ≤ b * X ^ k := by
    calc
      (1 : ℝ) ≤ (2 / η * k * P * f.z) ^ k := one_le_pow₀ hinv
      _ = b * X ^ k := by
        unfold b X
        rw [show -E * (k : ℝ) = -((k : ℝ) * E) by ring,Real.exp_neg,Real.exp_nat_mul,
          ← inv_pow,← mul_pow,← mul_pow]
        congr 1
        have hpos := Real.exp_pos E
        field_simp
  have hm : (Fintype.card A : ℝ) * b ≤ 1 :=
    (disjoint_mass f sets hd hl).trans (h.total.trans_le
      ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact hη'.trans hP)))
  have hcount : (Fintype.card A : ℝ) ≤ X ^ k := by
    calc
      _ = (Fintype.card A : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card A : ℝ) * (b * X ^ k) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (Fintype.card A : ℝ) * b * X ^ k := (mul_assoc _ _ _).symm
      _ ≤ 1 * X ^ k := mul_le_mul_of_nonneg_right hm (pow_nonneg hx k)
      _ = _ := one_mul _
  have hfac : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) := by
    rw [← Real.exp_nat_mul,mul_one]
    exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : 0 < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp k (by positivity) k)
  refine ⟨hcount,hcount.trans ?_⟩
  calc
    X ^ k = (k : ℝ) ^ k * (2 * Real.exp E / η * P) ^ k := by
      rw [← mul_pow]
      unfold X
      ring
    _ ≤ (Real.exp 1 ^ k * (k.factorial : ℝ)) * (2 * Real.exp E / η * P) ^ k :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = _ := by
      rw [mul_comm (Real.exp 1 ^ k),mul_assoc,← mul_pow]
      congr 2
      ring

end
end Unity.RecordMass
