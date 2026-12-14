module

public import UnityRelations.CyclotomicBox
public import UnityRelations.RoughFinite
public import UnityRelations.RoughRecords
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Unity.RoughReference
open Finset Real CyclotomicBox
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

def cross (a x : Digits n) : Prop := ∃ p, a p = x p

def mass : ℝ := ∑ p, ((n p+1:ℕ):ℝ)⁻¹

private theorem axis_slice (x : Digits n) (p : P) :
    (((univ : Finset (Digits n)).filter (fun a => a p = x p)).card : ℝ) =
      (Fintype.card (Digits n) : ℝ) / ((n p+1:ℕ):ℝ) := by
  classical
  have he : Fintype.piFinset (fun p => (univ : Finset (Fin (n p+1)))) =
      (univ : Finset (Digits n)) := by ext z; simp
  have hc := Fintype.card_filter_piFinset_eq_of_mem
    (fun p => (univ : Finset (Fin (n p+1)))) p (mem_univ (x p))
  simp only [he,card_univ,Fintype.card_fin] at hc
  have hp : (Fintype.card (Digits n) : ℝ) =
      ((n p+1:ℕ):ℝ) * (∏ q ∈ (univ : Finset P).erase p, ((n q+1:ℕ):ℝ)) := by
    change ((Fintype.card (∀ p, Fin (n p+1)) : ℕ):ℝ) = _
    rw [Fintype.card_pi,Nat.cast_prod,← mul_prod_erase _ _ (mem_univ p)]
    simp
  rw [hc,Nat.cast_prod,hp]
  field_simp

theorem cross_count (x : Digits n) :
    (((univ : Finset (Digits n)).filter (fun a => cross n a x)).card : ℝ) ≤
      Fintype.card (Digits n) * mass n := by
  classical
  have he : (univ.filter (fun a => cross n a x)) =
      (univ : Finset P).biUnion (fun p => univ.filter (fun a : Digits n => a p = x p)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨p,hp⟩ := (mem_filter.mp ha).2
      exact mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    · intro ha
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp ha
      exact mem_filter.mpr ⟨mem_univ _,p,(mem_filter.mp hp).2⟩
  rw [he]
  calc
    _ ≤ ∑ p : P, (((univ : Finset (Digits n)).filter (fun a => a p = x p)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := (univ : Finset P))
        (t := fun p => (univ : Finset (Digits n)).filter (fun a => a p = x p)))
    _ = _ := by simp_rw [axis_slice n x,div_eq_mul_inv,mass,mul_sum]

variable {X : Type*} (dig : X → Digits n)

def cost (S : Finset X) (a : Digits n) : ℝ :=
  (S.filter (fun x => cross n a (dig x))).card

theorem average (S : Finset X) :
    (∑ a : Digits n, cost n dig S a) ≤
      Fintype.card (Digits n) * (S.card * mass n) := by
  classical
  have he : (∑ a : Digits n, cost n dig S a) =
      ∑ x ∈ S, (((univ : Finset (Digits n)).filter (fun a => cross n a (dig x))).card : ℝ) := by
    have h₁ (a : Digits n) : cost n dig S a =
        ∑ x ∈ S, if cross n a (dig x) then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [cost,nsmul_eq_mul]
    have h₂ (x : X) : (((univ : Finset (Digits n)).filter
        (fun a => cross n a (dig x))).card : ℝ) =
        ∑ a : Digits n, if cross n a (dig x) then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [nsmul_eq_mul]
    simp_rw [h₁,h₂]
    exact sum_comm
  rw [he]
  refine (sum_le_sum fun x _ => cross_count n (dig x)).trans_eq ?_
  simp [nsmul_eq_mul]
  ring

/-- A single choice of reference vector works for at least half the family.
The parameter t may be a simpler upper bound on the reference prime mass. -/
theorem retain_half {A : Type*} (F : Finset A) (supp : A → Finset X)
    (j : ℕ) {t : ℝ} (ht : 0 < t) (hm : mass n ≤ t)
    (hj : 0 < j) (hs : ∀ f ∈ F, (supp f).card ≤ j) :
    ∃ a : Digits n, ∃ G : Finset A, G ⊆ F ∧ F.card ≤ 2*G.card ∧
      ∀ f ∈ G, cost n dig (supp f) a ≤ 2*((j:ℝ)*t) := by
  classical
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  let C (f : A) (a : Digits n) := cost n dig (supp f) a
  have hbase (f : A) (hf : f ∈ F) :
      (∑ a : Digits n, C f a) ≤ ((univ : Finset (Digits n)).card:ℝ)*((j:ℝ)*t) := by
    rw [card_univ]
    refine (average n dig _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (by exact_mod_cast hs f hf) hm
      (sum_nonneg fun _ _ => by positivity) hj0.le
  obtain ⟨a,_,h⟩ := RoughFinite.common_half F (univ : Finset (Digits n))
    ⟨0,mem_univ _⟩ C (mul_pos hj0 ht) (fun f _ a _ => by unfold C cost; positivity) hbase
  exact ⟨a,F.filter (fun f => C f a ≤ 2*((j:ℝ)*t)),filter_subset _ _,h,
    fun f hf => (mem_filter.mp hf).2⟩

/-- Each signed integer in [-K,K] has an exact alphabet letter. -/
def letter (K : ℕ) (z : ℤ) (hz : |z| ≤ (K:ℤ)) : Fin (2*K+1) :=
  ⟨(z+K).toNat,by
    have h := abs_le.mp hz
    omega⟩

theorem letter_decode (K : ℕ) (z : ℤ) (hz : |z| ≤ (K:ℤ)) :
    ((letter K z hz).val : ℤ) - K = z := by
  have h := abs_le.mp hz
  unfold letter
  simp only
  omega

def crossedSupport (C : Finset X) (a : Digits n) (c : X → ℤ) : Finset C :=
  univ.filter fun x => cross n a (dig x) ∧ c x ≠ 0

omit [Fintype P] [DecidableEq P] in
theorem crossedSupport_card (C : Finset X) (a : Digits n) (c : X → ℤ)
    (S : Finset X) (hS : ∀ x, x ∈ S ↔ c x ≠ 0) (hSC : S ⊆ C) :
    ((crossedSupport n dig C a c).card : ℝ) = cost n dig S a := by
  let e : C ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (crossedSupport n dig C a c).map e = S.filter (fun x => cross n a (dig x)) := by
    ext y
    simp only [mem_map,mem_filter,crossedSupport,mem_univ,true_and]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨hcross,hc⟩,rfl⟩
      exact ⟨(hS x).mpr hc,hcross⟩
    · rintro ⟨hy,ha⟩
      exact ⟨⟨y,hSC hy⟩,⟨ha,(hS y).mp hy⟩,rfl⟩
  have h := congrArg Finset.card he
  rw [card_map] at h
  unfold cost
  exact_mod_cast h

def packet (C : Finset X) (a : Digits n) (c : X → ℤ) (K k : ℕ)
    (hb : ∀ x, |c x| ≤ (K:ℤ)) (hk : (crossedSupport n dig C a c).card ≤ k) :
    RoughRecords.Packet C (Fin (2*K+1)) k :=
  ⟨⟨crossedSupport n dig C a c,hk⟩,fun x => letter K (c x.val.val) (hb x.val.val)⟩

def decode {C : Finset X} {K k : ℕ}
    (p : RoughRecords.Packet C (Fin (2*K+1)) k) (x : C) : ℤ :=
  if hx : x ∈ p.1.val then ((p.2 ⟨x,hx⟩).val : ℤ)-K else 0

omit [Fintype P] [DecidableEq P] in
/-- Equal packets give identical coefficients on every reference slice,
including zero coefficients. Nonzero coefficients there lie in C by the
common support envelope. -/
theorem packet_decode {C : Finset X} {a : Digits n} {c : X → ℤ} {K k : ℕ}
    (hb : ∀ x, |c x| ≤ (K:ℤ)) (hk : (crossedSupport n dig C a c).card ≤ k)
    {x : C} (hx : cross n a (dig x)) :
    decode (packet n dig C a c K k hb hk) x = c x := by
  by_cases hc : c x = 0
  · have hmem : x ∉ crossedSupport n dig C a c := by simp [crossedSupport,hc]
    unfold decode
    rw [dite_eq_right (show x ∉ (packet n dig C a c K k hb hk).1.val from hmem), hc]
  · have hmem : x ∈ crossedSupport n dig C a c := by simp [crossedSupport,hx,hc]
    unfold decode
    rw [dite_eq_left (show x ∈ (packet n dig C a c K k hb hk).1.val from hmem)]
    exact letter_decode K (c x.val) (hb x.val)


end
end Unity.RoughReference
