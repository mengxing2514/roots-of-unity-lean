module

public import UnityRelations.EntropyGainLaw

/-! Finite observations. Entropy and conditioning below are computed from
the atom probabilities themselves. The alphabet need not be finite. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical Pointwise

namespace Unity.EntropyGain

variable {Ω Ω' α β : Type*} {S : Finset Ω} {p : Ω → ℝ}

def support (S : Finset Ω) (X : Ω → α) : Finset α := S.image X

def fibre (S : Finset Ω) (X : Ω → α) (a : α) : Finset Ω :=
  S.filter fun x => X x = a

def pushed (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ x ∈ fibre S X a, p x

def obs (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  entropy (support S X) (pushed S p X)

def joint (X : Ω → α) (Y : Ω → β) (x : Ω) : α × β := (X x, Y x)

def given (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) (a : α) (x : Ω) : ℝ :=
  p x / pushed S p X a

@[simp] theorem mem_support {X : Ω → α} {a : α} :
    a ∈ support S X ↔ ∃ x ∈ S, X x = a := mem_image

@[simp] theorem mem_fibre {X : Ω → α} {a : α} {x : Ω} :
    x ∈ fibre S X a ↔ x ∈ S ∧ X x = a := mem_filter

theorem support_mem (X : Ω → α) {x : Ω} (hx : x ∈ S) : X x ∈ support S X :=
  mem_support.mpr ⟨x, hx, rfl⟩

theorem sum_fibres (S : Finset Ω) (X : Ω → α) (f : Ω → ℝ) :
    (∑ a ∈ support S X, ∑ x ∈ fibre S X a, f x) = ∑ x ∈ S, f x :=
  sum_fiberwise_of_maps_to (s := S) (t := support S X) (g := X)
    (fun _ hx => support_mem X hx) f

theorem mean_push (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) (f : α → ℝ) :
    mean (support S X) (pushed S p X) f = mean S p (fun x => f (X x)) := by
  unfold mean pushed
  refine Eq.trans ?_ (sum_fibres S X (fun x => p x * f (X x)))
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_fibre.mp hx).2]

theorem Law.pushed (h : Law S p) (X : Ω → α) :
    Law (support S X) (Unity.EntropyGain.pushed S p X) where
  pos a ha := by
    obtain ⟨x, hx, rfl⟩ := mem_support.mp ha
    exact sum_pos (fun z hz => h.pos z (mem_fibre.mp hz).1)
      ⟨x, mem_fibre.mpr ⟨hx, rfl⟩⟩
  total := (sum_fibres S X p).trans h.total

theorem Law.condition (h : Law S p) {X : Ω → α} {a : α} (ha : a ∈ support S X) :
    Law (fibre S X a) (given S p X a) where
  pos x hx := div_pos (h.pos x (mem_fibre.mp hx).1) ((h.pushed X).pos _ ha)
  total := by
    simp only [given, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ ((h.pushed X).pos _ ha).ne'

/-- Values on each fibre are averaged first, with their exact conditional probabilities. -/
theorem mean_fibres (h : Law S p) (X : Ω → α) (f : Ω → ℝ) :
    (∑ a ∈ support S X, pushed S p X a *
      mean (fibre S X a) (given S p X a) f) = mean S p f := by
  refine Eq.trans ?_ (sum_fibres S X (fun x => p x * f x))
  refine sum_congr rfl fun a ha => ?_
  rw [mean, mul_sum]
  exact sum_congr rfl fun x _ => by
    rw [given, ← mul_assoc, mul_div_cancel₀ _ ((h.pushed X).pos _ ha).ne']

theorem obs_eq (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) :
    obs S p X = mean S p (fun x => -Real.log (pushed S p X (X x))) :=
  mean_push S p X (fun a => -Real.log (pushed S p X a))

theorem Law.obs_nonneg (h : Law S p) (X : Ω → α) : 0 ≤ obs S p X := by
  rw [obs_eq]
  refine h.mean_nonneg fun x hx => neg_nonneg.mpr ?_
  exact Real.log_nonpos ((h.pushed X).pos _ (support_mem _ hx)).le
    (h.mass_le (filter_subset _ _))

/-- If X determines Y on the support, the entropy of Y is at most that of X. -/
theorem obs_mono (h : Law S p) {X : Ω → α} {Y : Ω → β}
    (imp : ∀ x ∈ S, ∀ y ∈ S, X x = X y → Y x = Y y) :
    obs S p Y ≤ obs S p X := by
  rw [obs_eq, obs_eq]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log ((h.pushed X).pos _ (support_mem X hx)) ?_)) (h.pos x hx).le
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => (h.pos y (mem_fibre.mp hy).1).le)
  intro y hy
  obtain ⟨hy, hxy⟩ := mem_fibre.mp hy
  exact mem_fibre.mpr ⟨hy, imp y hy x hx hxy⟩

theorem obs_equiv (h : Law S p) {X : Ω → α} {Y : Ω → β}
    (he : ∀ x ∈ S, ∀ y ∈ S, X x = X y ↔ Y x = Y y) :
    obs S p X = obs S p Y :=
  le_antisymm (obs_mono h fun x hx y hy => (he x hx y hy).mpr)
    (obs_mono h fun x hx y hy => (he x hx y hy).mp)

theorem obs_injective {X : Ω → α} (hi : Set.InjOn X S) : obs S p X = entropy S p := by
  rw [obs_eq, entropy, mean, mean]
  refine sum_congr rfl fun x hx => ?_
  have h : fibre S X (X x) = {x} := by
    ext y
    rw [mem_fibre, mem_singleton]
    exact ⟨fun a => hi a.1 hx a.2, fun h => h.symm ▸ ⟨hx, rfl⟩⟩
  rw [pushed, h, sum_singleton]

theorem obs_constant (h : Law S p) {X : Ω → α} (c : ∀ x ∈ S, ∀ y ∈ S, X x = X y) :
    obs S p X = 0 := by
  rw [obs_eq, mean]
  refine sum_eq_zero fun x hx => ?_
  have hh : fibre S X (X x) = S :=
    Finset.ext (fun y => mem_fibre.trans ⟨And.left, fun hy => ⟨hy, c y hy x hx⟩⟩)
  simp [pushed, hh, h.total]

/-- Equality of all finite test-function expectations implies equal entropy.
This is useful when the two sample spaces differ. -/
theorem obs_transport {T : Finset Ω'} {w : Ω' → ℝ} {X : Ω → α} {Y : Ω' → α}
    (eq : ∀ f : α → ℝ, mean S p (fun x => f (X x)) = mean T w (fun y => f (Y y))) :
    obs S p X = obs T w Y := by
  have hp : pushed S p X = pushed T w Y := by
    funext a
    have h := eq (fun b => if b = a then 1 else 0)
    simp only [mean, mul_ite, mul_one, mul_zero] at h
    simpa only [pushed, fibre, sum_filter] using h
  rw [obs_eq, obs_eq, hp]
  exact eq (fun a => -Real.log (pushed T w Y a))

end Unity.EntropyGain
