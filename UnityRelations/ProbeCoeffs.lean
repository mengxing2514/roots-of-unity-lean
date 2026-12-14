module

public import UnityRelations.ProbeSupportDefs

/-!
# Collecting the coefficients of a probe on a high support

Repeated occurrences of the same high root form a nonempty fibre. After
a probe, the sum of the integer coefficients on this fibre has depth at
most the number of occurrences, including when that sum vanishes.
-/

@[expose] public section

noncomputable section
namespace Unity.ProbeCoeffs
open Finset Unity.HeightUpper.Harmonic
open scoped Classical

private theorem depth_sum {ι : Type*} {A : Finset ι} {H : ℕ} (hp : 0 < H) (hA : A.Nonempty)
    (a : ι → ℤ) (ha : ∀ i, (a i).natAbs ≤ H) :
    depth H (∑ i ∈ A, a i) ≤ A.card := by
  have hab : (∑ i ∈ A, a i).natAbs ≤ A.card * H := by
    refine (Int.natAbs_sum_le A a).trans ?_
    simpa using (sum_le_sum (s := A) (fun i _ => ha i))
  have hpos := Nat.mul_pos (card_pos.mpr hA) hp
  unfold depth
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))

/-- Apply the probe to the full relation and to every proper support cut.
The same family of coefficient vectors works for all the cuts. -/
theorem aggregate {m d H n s q : ℕ} {Ω : Type} [Fintype Ω] (hH : 1 ≤ H) (hq : 1 ≤ q)
    (hm : 0 < m) (hc : m.Coprime d) (L : Ω → ℂ → ℤ)
    (hb : ∀ ω z, z ^ d = 1 → (L ω z).natAbs ≤ q)
    (hL : ∀ {r : ℕ}, 0 < r → r.Coprime d →
      ∀ {ι : Type} [Fintype ι] (x y : ι → ℂ) (c : ι → ℤ),
        (∀ i, x i ^ r = 1) → (∀ i, y i ^ d = 1) →
        ((∑ i, (c i : ℂ) * (x i * y i)) = 0 →
          ∀ ω, (∑ i, (c i : ℂ) * (x i * (L ω (y i) : ℂ))) = 0) ∧
        ((∑ i, (c i : ℂ) * (x i * y i)) ≠ 0 →
          Fintype.card Ω ≤ 4 * (univ.filter (fun ω =>
            (∑ i, (c i : ℂ) * (x i * (L ω (y i) : ℂ))) ≠ 0)).card))
    (z : Fin s → ℂ) (hi : Function.Injective z)
    (hv : Unity.ProbeSupport.Valid m d H n (Finset.univ.image z)) :
    ∃ c : Ω → Fin s → ℤ, (∀ ω, (∑ i, (c ω i : ℂ) * z i) = 0) ∧
      (∀ ω, (∑ i, depth (H*q) (c ω i)) ≤ n) ∧
      ∀ I : Finset (Fin s), I.Nonempty → I ≠ univ →
        Fintype.card Ω ≤ 4 * (univ.filter (fun ω =>
          (∑ i ∈ I, (c ω i : ℂ) * z i) ≠ 0)).card := by
  obtain ⟨_,hz,k,hk,x,y,p,hx,hy,hp,hzero,hcut⟩ := hv
  have hmem (i : Fin k) : x i ∈ univ.image z := hx ▸ mem_image_of_mem x (mem_univ i)
  have hxm (i : Fin k) : x i ^ m = 1 := hz _ (hmem i)
  have hex (i : Fin k) : ∃ j, z j = x i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hmem i)
    exact ⟨j,hj⟩
  choose f hf using hex
  let B := fun j => univ.filter fun i => f i = j
  have hB (j : Fin s) : (B j).Nonempty := by
    have hj : z j ∈ univ.image x := hx.symm ▸ mem_image_of_mem z (mem_univ j)
    obtain ⟨i,hi',he⟩ := mem_image.mp hj
    exact ⟨i,mem_filter.mpr ⟨hi',hi ((hf i).trans he)⟩⟩
  let a := fun ω i => p i * L ω (y i)
  let c := fun ω j => ∑ i ∈ B j, a ω i
  let S := fun I : Finset (Fin s) => univ.filter fun i => f i ∈ I
  have hsum (I : Finset (Fin s)) (ω : Ω) :
      ∑ j ∈ I, (c ω j : ℂ) * z j =
        ∑ i ∈ S I, (p i : ℂ) * (x i * (L ω (y i) : ℂ)) := by
    unfold S
    rw [← sum_fiberwise_eq_sum_filter]
    refine sum_congr rfl ?_
    intro j _
    unfold c
    rw [Int.cast_sum,sum_mul]
    refine sum_congr rfl ?_
    intro i hi'
    have he : f i = j := (mem_filter.mp hi').2
    unfold a
    rw [Int.cast_mul,← he,hf i,mul_assoc,mul_comm (L ω (y i) : ℂ)]
  refine ⟨c,?_,?_,?_⟩
  · intro ω
    rw [hsum]
    have hs : S univ = univ := filter_true_of_mem fun i _ => mem_univ (f i)
    rw [hs]
    exact (hL hm hc x y p hxm hy).1 hzero ω
  · intro ω
    have ha (i : Fin k) : (a ω i).natAbs ≤ H * q := by
      rw [show a ω i = p i * L ω (y i) from rfl,Int.natAbs_mul]
      exact Nat.mul_le_mul (hp i) (hb ω (y i) (hy i))
    calc
      _ ≤ ∑ j, (B j).card := sum_le_sum fun j _ =>
        depth_sum (Nat.mul_pos hH hq) (hB j) (a ω) ha
      _ = k := by
        unfold B
        rw [sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ n := hk
  · intro I hI hne
    have hn := hcut (I.image z) (image_subset_image (subset_univ _)) (hI.image z)
      (fun he => hne (image_injective hi he))
    have hs : (univ.filter fun i => x i ∈ I.image z) = S I := by
      ext i
      simp only [mem_filter,S,mem_univ,true_and]
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact hi (he.trans (hf i).symm) ▸ hj
      · intro h
        exact mem_image.mpr ⟨f i,h,hf i⟩
    rw [hs,← sum_coe_sort] at hn
    simp_rw [hsum,← sum_coe_sort (S I)]
    exact (hL hm hc (fun i : S I => x i) (fun i => y i) (fun i => p i)
      (fun i => hxm i) (fun i => hy i)).2 hn

end Unity.ProbeCoeffs
end
