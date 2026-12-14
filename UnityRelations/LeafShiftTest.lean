module

public import UnityRelations.CorrelationGinibre
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Finite vector tests on a Ginibre grid -/

@[expose] public section
noncomputable section
namespace Unity.LeafShift
open Unity.Correlation Finset
open scoped Classical

variable {α G : Type*} [Fintype α] [AddCommGroup G]

def hit {X : Type*} (x y : X) : ℝ := if y = x then 1 else 0

private def reflect (u z : ℂ) := u + u - z

private def test (u : α → ℂ) (s : ℝ) (z y : ℂ) : ℝ :=
  s * hit z y - ∑ i, hit (reflect (u i) z) y

private theorem hit_sum {z : ℂ} {T : Finset ℂ} (h : z ∈ T) (f : ℂ → ℝ) :
    ∑ y ∈ T, hit z y * f y = f z := by
  simp [hit, ite_mul, h]

private theorem test_sum (u : α → ℂ) (s : ℝ) {z : ℂ} {T : Finset ℂ}
    (hz : z ∈ T) (hu : ∀ i, reflect (u i) z ∈ T) (f : ℂ → ℝ) :
    ∑ y ∈ T, test u s z y * f y =
      s * f z - ∑ i, f (reflect (u i) z) := by
  simp only [test, sub_mul, mul_assoc, sum_mul, sum_sub_distrib, ← mul_sum, hit_sum hz]
  rw [sum_comm]
  exact congrArg (fun w => s * f z - w) (sum_congr rfl fun i _ => hit_sum (hu i) f)

private theorem doubled {H : Type*} [AddCommGroup H] [IsAddTorsionFree H] (v w : H) :
    v + v = w + w ↔ v = w :=
  ⟨fun h => doubles_of_torsionFree H h, fun h => by rw [h]⟩

private theorem same (v w : ℂ) : hit (v-w) (v+w) = hit 0 w := by
  have he : v+w = v-w ↔ w = 0 := by
    rw [← sub_eq_zero, show v+w-(v-w) = w+w by abel, ← doubled w 0, zero_add]
  simp only [hit, he]

private theorem cross₁ (z v w : ℂ) :
    hit (reflect z (v-w)) (v+w) = hit z v := by
  have he : v+w = reflect z (v-w) ↔ v = z := by
    rw [reflect, eq_sub_iff_add_eq, add_add_sub_cancel, doubled]
  simp only [hit, he]

private theorem cross₂ (z v w : ℂ) :
    hit (v-w) (reflect z (v+w)) = hit z v := by
  have he : reflect z (v+w) = v-w ↔ v = z := by
    rw [reflect, sub_eq_iff_eq_add, add_comm (v-w), add_add_sub_cancel, doubled, eq_comm]
  simp only [hit, he]

private theorem parallel_hit (a b v w : ℂ) :
    hit (reflect b (v-w)) (reflect a (v+w)) = hit (a-b) w := by
  have he : reflect a (v+w) = reflect b (v-w) ↔ w = a-b := by
    rw [reflect, reflect, ← sub_eq_zero, show a+a-(v+w)-(b+b-(v-w)) =
      ((a-b)+(a-b))-(w+w) by abel, sub_eq_zero, doubled, eq_comm]
  simp only [hit, he]

private theorem dot_test (u : α → ℂ) (s : ℝ) (v w : ℂ) (T : Finset ℂ)
    (hz : v+w ∈ T) (hu : ∀ i, reflect (u i) (v+w) ∈ T) :
    ∑ y ∈ T, test u s (v+w) y * test u s (v-w) y =
      s^2 * hit 0 w + (∑ i, ∑ j, hit (u i-u j) w) - 2*s*(∑ i, hit (u i) v) := by
  rw [test_sum u s hz hu (test u s (v-w))]
  simp only [test, same, cross₁, cross₂, parallel_hit, sum_sub_distrib, ← mul_sum]
  ring

/-- Reflections around the sample points turn the square of a conditional
mean into an average evaluated at sample differences. -/
def kernel (x : G) (u : α → ℂ) (s : ℝ) (p q : G × ℂ) : ℝ :=
  s^2 * (hit x p.1 * hit ((0,0) : G × ℂ) q) +
    (∑ i, ∑ j, hit x p.1 * hit ((0, u i-u j) : G × ℂ) q) -
    2*s * (∑ i, hit (x,u i) p * hit 0 q.1)

omit [AddCommGroup G] in
private theorem hit_prod (x : G) (y : ℂ) (p : G × ℂ) :
    hit (x,y) p = hit x p.1 * hit y p.2 := by
  rcases p with ⟨z,w⟩
  simp [hit, mul_ite, ← ite_and, and_comm]

private theorem history [IsAddTorsionFree G] (x v w : G) :
    (v+w = x ∧ v-w = x) ↔ v = x ∧ w = 0 := by
  constructor
  · rintro ⟨ha, hb⟩
    have he : v = x := (doubled v x).mp (by
      calc
        v+v = (v+w)+(v-w) := by abel
        _ = x+x := by rw [ha,hb])
    exact ⟨he, sub_eq_self.mp (he ▸ hb)⟩
  · rintro ⟨rfl,rfl⟩
    simp

private def coord (x : G) (u : α → ℂ) (s : ℝ) (p : G × ℂ) (y : ℂ) : ℝ :=
  if p.1 = x then test u s p.2 y else 0

theorem finite_test [IsAddTorsionFree G] (x : G) (u : α → ℂ) (s : ℝ)
    (R : Finset (G × ℂ)) :
    ∃ (T : Finset ℂ) (φ : G × ℂ → ℂ → ℝ), ∀ p q : G × ℂ, p+q ∈ R →
      kernel x u s p q = ∑ y ∈ T, φ (p+q) y * φ (p-q) y := by
  let T := R.image Prod.snd ∪ R.biUnion (fun z => univ.image (fun i => reflect (u i) z.2))
  refine ⟨T, coord x u s, ?_⟩
  rintro ⟨a,v⟩ ⟨b,w⟩ hz
  have hz' : v+w ∈ T := mem_union_left _ (mem_image_of_mem Prod.snd hz)
  have hu (i : α) : reflect (u i) (v+w) ∈ T := by
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨_, hz, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
  by_cases h : a = x ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    have haa : hit a a = 1 := by simp [hit]
    have hzz : hit (0 : G) 0 = 1 := by simp [hit]
    simp only [kernel, hit_prod, coord, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
      add_zero, sub_zero, ite_true, haa, hzz, one_mul, mul_one]
    exact (dot_test u s v w T hz' hu).symm
  · have hf : ¬(a+b = x ∧ a-b = x) := mt (history x a b).mp h
    have hl : hit x a = 0 ∨ hit 0 b = 0 := by
      by_cases ha : a = x
      · exact Or.inr (ite_eq_right fun hb => h ⟨ha,hb⟩)
      · exact Or.inl (ite_eq_right ha)
    have hv : ∀ y : ℂ, coord x u s ((a,v)+(b,w)) y * coord x u s ((a,v)-(b,w)) y = 0 := by
      intro y
      by_cases ha : a+b = x
      · have hb : a-b ≠ x := fun hb => hf ⟨ha,hb⟩
        simp [coord,hb]
      · simp [coord,ha]
    rw [sum_eq_zero (fun y _ => hv y)]
    rcases hl with hl | hl <;> simp [kernel, hit_prod, hl]

end Unity.LeafShift
end
