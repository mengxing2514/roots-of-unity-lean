module

public import UnityRelations.EntropyGainConditional

/-! Two independent conditional draws. Their joint probability at (x,z)
is p(x)p(z) divided by the probability of their common conditioning value. -/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical Pointwise

namespace Unity.EntropyGain

variable {Ω α β γ : Type*} {S : Finset Ω} {p : Ω → ℝ}

def copied (S : Finset Ω) (Y : Ω → β) : Finset (Ω × Ω) :=
  (S ×ˢ S).filter fun a => Y a.2 = Y a.1

def coupled (S : Finset Ω) (p : Ω → ℝ) (Y : Ω → β) (a : Ω × Ω) : ℝ :=
  p a.1 * given S p Y (Y a.1) a.2

@[simp] theorem mem_copied {Y : Ω → β} {a : Ω × Ω} :
    a ∈ copied S Y ↔ (a.1 ∈ S ∧ a.2 ∈ S) ∧ Y a.2 = Y a.1 := by
  simp [copied]

theorem sum_copied (S : Finset Ω) (Y : Ω → β) (f : Ω × Ω → ℝ) :
    (∑ a ∈ copied S Y, f a) = ∑ x ∈ S, ∑ y ∈ fibre S Y (Y x), f (x,y) := by
  rw [copied, sum_filter, sum_product]
  simp only [fibre, sum_filter]

theorem copy_first (h : Law S p) (Y : Ω → β) (f : Ω → ℝ) :
    mean (copied S Y) (coupled S p Y) (fun a => f a.1) = mean S p f := by
  rw [mean, sum_copied, mean]
  refine sum_congr rfl fun x hx => ?_
  simp only [coupled, ← sum_mul, ← mul_sum, (h.condition (support_mem Y hx)).total, mul_one]

theorem copy_second (h : Law S p) (Y : Ω → β) (f : Ω → ℝ) :
    mean (copied S Y) (coupled S p Y) (fun a => f a.2) = mean S p f := by
  refine Eq.trans ?_ (copy_first h Y f)
  have sw (a : Ω × Ω) (ha : a ∈ copied S Y) : a.swap ∈ copied S Y := by
    obtain ⟨⟨hx, hy⟩, he⟩ := mem_copied.mp ha
    exact mem_copied.mpr ⟨⟨hy, hx⟩, he.symm⟩
  unfold mean
  refine sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) sw sw
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro a ha
  have he := (mem_copied.mp ha).2
  simp only [coupled, given, Prod.fst_swap, Prod.snd_swap, he]
  ring

theorem copy_law (h : Law S p) (Y : Ω → β) :
    Law (copied S Y) (coupled S p Y) where
  pos a ha := by
    obtain ⟨⟨hx, hz⟩, he⟩ := mem_copied.mp ha
    exact mul_pos (h.pos _ hx) ((h.condition (support_mem Y hx)).pos _ (mem_fibre.mpr ⟨hz, he⟩))
  total := by
    have hm := copy_first h Y (fun _ => 1)
    simpa [mean, h.total] using hm

theorem copy_support (S : Finset Ω) (Y : Ω → β) :
    support (copied S Y) (fun a => Y a.1) = support S Y := by
  ext b
  rw [mem_support, mem_support]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1, (mem_copied.mp ha).1.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x,x), mem_copied.mpr ⟨⟨hx, hx⟩, rfl⟩, rfl⟩

theorem copy_pushed (h : Law S p) (Y : Ω → β) :
    pushed (copied S Y) (coupled S p Y) (fun a => Y a.1) = pushed S p Y := by
  funext b
  have hm := copy_first h Y (fun x => if Y x = b then 1 else 0)
  simp only [mean, mul_ite, mul_one, mul_zero] at hm
  simpa only [pushed, fibre, sum_filter] using hm

theorem copy_fibre (S : Finset Ω) (Y : Ω → β) (b : β) :
    fibre (copied S Y) (fun a => Y a.1) b = fibre S Y b ×ˢ fibre S Y b := by
  ext z
  simp only [mem_fibre, mem_copied, mem_product]
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2.trans h.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.2.1⟩, h.2.2.trans h.1.2.symm⟩, h.1.2⟩⟩

/-- A product test can be integrated one factor at a time. -/
theorem mean_product (A : Finset α) (B : Finset β) (w : α → ℝ) (v : β → ℝ)
    (f : α × β → ℝ) :
    mean (A ×ˢ B) (fun a => w a.1 * v a.2) f =
      mean A w (fun x => mean B v (fun y => f (x,y))) := by
  rw [mean, sum_product, mean]
  refine sum_congr rfl fun x _ => ?_
  rw [mean, mul_sum]
  exact sum_congr rfl fun y _ => mul_assoc _ _ _

theorem obs_product_push (S : Finset Ω) (p : Ω → ℝ) (X : Ω → α) (F : α × α → γ) :
    obs (S ×ˢ S) (fun a => p a.1 * p a.2) (fun a => F (X a.1, X a.2)) =
      obs (support S X ×ˢ support S X)
        (fun a => pushed S p X a.1 * pushed S p X a.2) F := by
  apply obs_transport
  intro g
  rw [mean_product, mean_product, mean_push]
  exact sum_congr rfl fun x _ => congrArg (fun u => p x * u)
    (mean_push S p X (fun y => g (F (X x, y)))).symm

/-- Conditional entropy of any function of the two independent draws. -/
theorem copy_formula (h : Law S p) (X : Ω → α) (Y : Ω → β) (F : α × α → γ) :
    obs (copied S Y) (coupled S p Y)
      (joint (fun a => F (X a.1, X a.2)) (fun a => Y a.1)) -
      obs (copied S Y) (coupled S p Y) (fun a => Y a.1) =
    ∑ b ∈ support S Y, pushed S p Y b *
      obs (support (fibre S Y b) X ×ˢ support (fibre S Y b) X)
        (fun a => pushed (fibre S Y b) (given S p Y b) X a.1 *
          pushed (fibre S Y b) (given S p Y b) X a.2) F := by
  rw [obs_chain (copy_law h Y), copy_support, copy_pushed h]
  refine sum_congr rfl fun b _ => ?_
  apply congrArg (fun z => pushed S p Y b * z)
  rw [copy_fibre, ← obs_product_push]
  apply obs_transport
  intro g
  refine sum_congr rfl fun a ha => ?_
  have he := (mem_fibre.mp (mem_product.mp ha).1).2
  simp only [given, copy_pushed h, coupled, he]
  ring

theorem entropy_pair {A : Finset α} {w : α → ℝ} (h : Law A w) :
    entropy (A ×ˢ A) (fun a => w a.1 * w a.2) = 2 * entropy A w := by
  rw [entropy, mean, sum_product]
  calc
    _ = ∑ x ∈ A, (w x * -Real.log (w x) + w x * entropy A w) := by
      refine sum_congr rfl fun x hx => ?_
      calc
        _ = ∑ y ∈ A, ((w x * -Real.log (w x)) * w y + w x * (w y * -Real.log (w y))) := by
          refine sum_congr rfl fun y hy => ?_
          rw [Real.log_mul (h.pos x hx).ne' (h.pos y hy).ne']
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.total, mul_one, entropy, mean]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, h.total, one_mul, entropy, mean, two_mul]

theorem obs_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (w : G → ℝ) :
    obs (A ×ˢ A) (fun a => w a.1 * w a.2) (fun a => a.1 - a.2) = diffEntropy A w := by
  have hs : support (A ×ˢ A) (fun a => a.1 - a.2) = A - A := by
    ext z
    rw [mem_support, Finset.mem_sub]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1, (mem_product.mp ha).1, a.2, (mem_product.mp ha).2, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x,y), mem_product.mpr ⟨hx, hy⟩, rfl⟩
  rw [obs, hs, diffEntropy]
  apply congrArg (entropy (A - A))
  funext z
  unfold pushed difference
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp

end Unity.EntropyGain
