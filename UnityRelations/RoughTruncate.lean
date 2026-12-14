module

public import UnityRelations.BoundaryTransport
public import UnityRelations.RelationAxes
public import UnityRelations.RoughPrimeBounds

@[expose] public section

namespace Unity.RoughTruncate

open Finset Real CyclotomicBox BoundaryTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

variable {R T : Finset ℕ} (hTR : T ⊆ R)

def pull (x : Digits (n R)) : Digits (n T) :=
  fun p => x ⟨p.val,hTR p.property⟩

def push (_ : T ⊆ R) (z : Digits (n T)) : Digits (n R) :=
  fun p => if hp : p.val ∈ T then z ⟨p.val,hp⟩ else 0

@[simp] theorem pull_push (z : Digits (n T)) : pull hTR (push hTR z) = z := by
  funext p
  exact dite_eq_left p.property

theorem push_inj : Function.Injective (push hTR) := fun _ _ h =>
  (pull_push hTR _).symm.trans ((congrArg (pull hTR) h).trans (pull_push hTR _))

theorem push_pull_of_zero {x : Digits (n R)} (hx : ∀ p : P R, p.val ∉ T → x p = 0) :
    push hTR (pull hTR x) = x := by
  funext p
  by_cases hp : p.val ∈ T
  · simp [pull,push,hp]
  · simp [push,hp,hx p hp]

def cutting (c : Digits (n R) → ℤ) : Digits (n T) → ℤ := c ∘ push hTR

def NoOutside (c : Digits (n R) → ℤ) : Prop :=
  ∀ x, c x ≠ 0 → ∀ p : P R, p.val ∉ T → x p = 0

private theorem value_push (z : Digits (n T)) :
    PrimeCycle.value (n R) (push hTR z) = PrimeCycle.value (n T) z := by
  classical
  let i : P T ↪ P R := ⟨fun p => ⟨p.val,hTR p.property⟩,fun _ _ h => Subtype.ext (congrArg (fun q : P R => q.val) h)⟩
  let I : Finset (P R) := univ.map i
  unfold PrimeCycle.value
  calc
    _ = ∏ p ∈ I, PrimeCycle.phase (n R) p ^ (push hTR z p).val := by
      symm
      apply prod_subset (subset_univ I)
      intro p _ hp
      have hn : p.val ∉ T := fun he => hp (mem_map.mpr ⟨⟨p.val,he⟩,mem_univ _,rfl⟩)
      simp [push,hn]
    _ = _ := by
      dsimp only [I]
      rw [prod_map]
      exact prod_congr rfl fun p _ => by
        have hi : push hTR z (i p) = z p := dite_eq_left p.property
        rw [hi]
        rfl

theorem support_cutting (c : Digits (n R) → ℤ) (hc : NoOutside (T := T) c) :
    (RelationAxes.support (n T) (cutting hTR c)).map ⟨push hTR,push_inj hTR⟩ =
      RelationAxes.support (n R) c := by
  classical
  ext x
  rw [Finset.mem_map,RelationAxes.mem_support]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change cutting hTR c y ≠ 0
    exact (RelationAxes.mem_support _).mp hy
  · intro hx
    refine ⟨pull hTR x, (RelationAxes.mem_support _).mpr ?_, push_pull_of_zero hTR (hc x hx)⟩
    change c (push hTR (pull hTR x)) ≠ 0
    rwa [push_pull_of_zero hTR (hc x hx)]

theorem total_cutting (c : Digits (n R) → ℤ) (hc : NoOutside (T := T) c) :
    PrimeCycle.total (n T) (cutting hTR c) = PrimeCycle.total (n R) c := by
  classical
  let e : Digits (n T) ↪ Digits (n R) := ⟨push hTR,push_inj hTR⟩
  let I : Finset (Digits (n R)) := univ.map e
  have hsub : RelationAxes.support (n R) c ⊆ I := by
    rw [← support_cutting hTR c hc]
    exact map_subset_map.mpr (subset_univ _)
  unfold PrimeCycle.total
  calc
    _ = ∑ x ∈ I, (c x : ℂ)*PrimeCycle.value (n R) x := by
      dsimp only [I]
      rw [sum_map]
      exact sum_congr rfl fun _ _ => by rw [Function.Embedding.coeFn_mk,value_push]; rfl
    _ = _ := sum_subset (subset_univ _) (fun x _ hx => by
      have hz : c x = 0 := by
        by_contra hn
        exact hx (hsub ((RelationAxes.mem_support _).mpr hn))
      simp [hz])

theorem minimal_cutting {c : Digits (n R) → ℤ} (hc : NoOutside (T := T) c)
    (hm : RelationAxes.Minimal (n R) c) :
    RelationAxes.Minimal (n T) (cutting hTR c) := by
  classical
  have hne : cutting hTR c ≠ 0 := by
    intro hz
    apply hm.2.1
    funext x
    by_contra hx
    change c x ≠ 0 at hx
    have h := congrFun hz (pull hTR x)
    change c (push hTR (pull hTR x)) = 0 at h
    rw [push_pull_of_zero hTR (hc _ hx)] at h
    exact hx h
  refine ⟨(total_cutting hTR c hc).trans hm.1,hne,?_⟩
  intro U hz
  let V : Set (Digits (n R)) := pull hTR ⁻¹' U
  let c' := RelationAxes.mask (n R) c V
  have hV : NoOutside (T := T) c' := by
    intro x hx
    apply hc x
    exact (by simpa only [c',RelationAxes.mask,ite_ne_right_iff] using hx : x ∈ V ∧ c x ≠ 0).2
  have he : cutting hTR c' = RelationAxes.mask (n T) (cutting hTR c) U := by
    funext x
    simp [cutting,c',RelationAxes.mask,V]
  have ht : PrimeCycle.total (n R) c' = 0 := by
    rw [← total_cutting hTR c' hV,he,hz]
  rcases hm.2.2 V ht with h | h
  · left
    rw [← he,show c'=0 from h]
    rfl
  · right
    rw [← he,show c'=c from h]

theorem cutting_injOn : Set.InjOn (cutting hTR) {c | NoOutside (T := T) c} := by
  intro f hf g hg he
  funext x
  by_cases hx : ∀ p : P R, p.val ∉ T → x p = 0
  · have hh := congrFun he (pull hTR x)
    change f (push hTR (pull hTR x)) = g (push hTR (pull hTR x)) at hh
    rwa [push_pull_of_zero hTR hx] at hh
  · have hf' : f x = 0 := by by_contra hf'; exact hx (hf x hf')
    have hg' : g x = 0 := by by_contra hg'; exact hx (hg x hg')
    rw [hf',hg']

def cutoff (R : Finset ℕ) (j : ℕ) : Finset ℕ := R.filter (· ≤ j)

theorem cutoff_sub (R : Finset ℕ) (j : ℕ) : cutoff R j ⊆ R := filter_subset _ _

theorem noOutside_cutoff {j : ℕ} {c : Digits (n R) → ℤ}
    (hR : ∀ p ∈ R, p.Prime) (hc : RelationAxes.Minimal (n R) c)
    (hz : c 0 ≠ 0) (hj : (RelationAxes.support (n R) c).card = j) :
    NoOutside (T := cutoff R j) c := by
  intro x hx p hp
  by_contra hpx
  have hj' : j < p.val := by
    by_contra! h
    exact hp (mem_filter.mpr ⟨p.property,h⟩)
  have he (q : P R) : n R q+1 = q.val :=
    Nat.sub_add_cancel (hR q q.property).one_lt.le
  have hpr (q : P R) : (n R q+1).Prime := by rw [he]; exact hR q q.property
  have hco (q r : P R) (h : q ≠ r) : (n R q+1).Coprime (n R r+1) := by
    rw [he,he]
    exact (Nat.coprime_primes (hR q q.property) (hR r r.property)).mpr
      (fun h' => h (Subtype.ext h'))
  have hbound := RelationAxes.axis_bound (n R) hpr hco hc
    ((RelationAxes.mem_support _).mpr hx) ((RelationAxes.mem_support _).mpr hz) (p := p) hpx
  rw [he,hj] at hbound
  exact hj'.not_ge hbound

theorem initial_envelope {R : Finset ℕ} {j : ℕ} (hj : 0 < j)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≤ j) :
    ((univ : Finset (Digits (n R))).card : ℝ) ≤
      j * exp (exp (log (2*(j:ℝ)))) := by
  have hj₀ : (0:ℝ) < j := by exact_mod_cast hj
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hEq : CyclotomicRank.order (n R) = ∏ p ∈ R,p := by
    unfold CyclotomicRank.order
    have he (p : P R) : n R p+1 = p.val := Nat.sub_add_cancel (hR p p.property).1.one_lt.le
    simp only [he]
    exact (Finset.prod_subtype R (fun _ => Iff.rfl) id).symm
  have hM := RoughPrimeBounds.modulus_bound (F := R) hj₀.le
    (fun p hp => ⟨(hR p hp).1, by exact_mod_cast (hR p hp).2⟩)
  rw [card_univ,← CyclotomicRank.order_eq_card,hEq,exp_log (by positivity)]
  refine hM.trans ?_
  have hlog : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    simpa using (show (2:ℝ)*log 2 ≤ 2 by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))])
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog hj₀.le)).trans
    (le_mul_of_one_le_left (exp_pos _).le hj₁)

def Rooted (R : Finset ℕ) (j K : ℕ) (c : Digits (n R) → ℤ) : Prop :=
  RelationAxes.Minimal (n R) c ∧ c 0 ≠ 0 ∧
    (RelationAxes.support (n R) c).card = j ∧ (∀ x, |c x| ≤ (K : ℤ))

/-- Remove every prime coordinate larger than the common support size. The
restriction is injective on the input family and preserves every condition. -/
theorem truncate_family {j K : ℕ} (hR : ∀ p ∈ R, p.Prime)
    (F : Finset (Digits (n R) → ℤ)) (hF : ∀ c ∈ F, Rooted R j K c) :
    ∃ G : Finset (Digits (n (cutoff R j)) → ℤ), G.card = F.card ∧
      ∀ c ∈ G, Rooted (cutoff R j) j K c := by
  classical
  let T := cutoff R j
  let hRT := cutoff_sub R j
  let f := cutting hRT
  let G := F.image f
  have ho (c) (hc : c ∈ F) : NoOutside (T := T) c :=
    noOutside_cutoff hR (hF c hc).1 (hF c hc).2.1 (hF c hc).2.2.1
  have hG : G.card = F.card :=
    card_image_of_injOn fun c hc b hb h => cutting_injOn hRT (ho c hc) (ho b hb) h
  refine ⟨G,hG,?_⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  have hs := congrArg Finset.card (support_cutting hRT b (ho b hb))
  rw [card_map] at hs
  have hzero : push hRT (0 : Digits (n T)) = 0 :=
    push_pull_of_zero hRT (x := 0) (fun _ _ => rfl)
  refine ⟨minimal_cutting hRT (ho b hb) (hF b hb).1,?_,
    hs.trans (hF b hb).2.2.1,fun t => (hF b hb).2.2.2 _⟩
  change b (push hRT 0) ≠ 0
  rw [hzero]
  exact (hF b hb).2.1

/-- An estimate on a box with primes at most the support size suffices for
the same rooted estimate on an arbitrary finite set of primes. -/
theorem bound_of_small_axes {Y j K : ℕ} {B : ℝ} (hR : ∀ p ∈ R, p.Prime ∧ Y < p)
    (hsmall : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ Y < p ∧ p ≤ j) →
      ∀ G : Finset (Digits (n T) → ℤ), (∀ c ∈ G, Rooted T j K c) → (G.card : ℝ) ≤ B)
    (F : Finset (Digits (n R) → ℤ)) (hF : ∀ c ∈ F, Rooted R j K c) :
    (F.card : ℝ) ≤ B := by
  obtain ⟨G,hG,hgood⟩ := truncate_family (fun p hp => (hR p hp).1) F hF
  rw [← hG]
  refine hsmall (cutoff R j) (fun p hp => ?_) G hgood
  have h := mem_filter.mp hp
  exact ⟨(hR p h.1).1,(hR p h.1).2,h.2⟩


end
end Unity.RoughTruncate
