module

public import UnityRelations.HeightEdgesDefs
public import UnityRelations.CyclotomicSlice
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Adjoining the third roots. Normalize the three representatives of
the cyclotomic slice by the first one so the first direction is one. -/
noncomputable section
namespace Unity.HeightEdges
open Unity.CyclotomicSlice Finset
open scoped Classical

structure Third (m : ℕ) where
  w : ℂ
  v : ℂ
  w_pow : w ^ (3*m) = 1
  v_pow : v ^ (3*m) = 1
  w_ne_zero : w ≠ 0
  v_ne_one : v ≠ 1
  w_separate : ∀ z : ℂ, z ^ m = 1 → w*z ≠ 1 ∧ w*z ≠ v
  kernel : ∀ a b c : ℂ, a ∈ B m → b ∈ B m → c ∈ B m →
    (a + w*b + v*c = 0 ↔ a = b ∧ b = c)

variable {m y : ℕ}

private theorem representative_pow (S : Slice m 3) (i : Fin 3) :
    S.u i ^ (3*m) = 1 := by
  have h := (S.e (i,⟨1,one_pow m⟩)).property
  rw [S.coe_e] at h
  simpa only [mul_one,Nat.mul_comm m 3] using h

private theorem separated (S : Slice m 3) {i j : Fin 3} (hij : i ≠ j)
    {z : ℂ} (hz : z ^ m = 1) : S.u i * z ≠ S.u j := by
  intro he
  have h : S.e (i,⟨z,hz⟩) = S.e (j,⟨1,one_pow m⟩) := by
    apply Subtype.ext
    rw [S.coe_e,S.coe_e]
    exact he.trans (mul_one _).symm
  exact hij (congrArg Prod.fst (S.e.injective h))

theorem third_exists (hm : 0 < m) (h3 : ¬3 ∣ m) : Nonempty (Third m) := by
  let S := slice hm (by decide : Nat.Prime 3)
  have hn (i : Fin 3) : S.u i ≠ 0 :=
    (show RootColour.IsRoot (S.u i) from ⟨3*m,by omega,representative_pow S i⟩).ne_zero
  have hp (i : Fin 3) : (S.u i / S.u 0) ^ (3*m) = 1 := by
    rw [div_pow,representative_pow,representative_pow,div_one]
  have hs (i j : Fin 3) (hij : i ≠ j) (z : ℂ) (hz : z^m = 1) :
      S.u i / S.u 0 * z ≠ S.u j / S.u 0 := by
    intro h
    rw [div_mul_eq_mul_div] at h
    exact separated S hij hz (by
      simpa only [div_mul_cancel₀ _ (hn 0)] using congrArg (fun a => a * S.u 0) h)
  refine ⟨S.u 1 / S.u 0,S.u 2 / S.u 0,hp _,hp _,div_ne_zero (hn _) (hn _),?_,?_,?_⟩
  · simpa only [mul_one,div_self (hn 0)] using hs 2 0 (by decide) 1 (one_pow _)
  · intro z hz
    exact ⟨by simpa only [div_self (hn 0)] using hs 1 0 (by decide) z hz,
      hs 1 2 (by decide) z hz⟩
  · intro a b c ha hb hc
    let f : Fin 3 → ℂ := ![a,b,c]
    have hf (i : Fin 3) : f i ∈ B m := by
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have he : S.u 0 * (a + S.u 1 / S.u 0 * b + S.u 2 / S.u 0 * c) =
        ∑ i, S.u i * f i := by
      rw [Fin.sum_univ_three]
      change _ = S.u 0*a + S.u 1*b + S.u 2*c
      rw [mul_add,mul_add,← mul_assoc (S.u 0) (_ / _) b,
        ← mul_assoc (S.u 0) (_ / _) c,mul_div_cancel₀ _ (hn 0),mul_div_cancel₀ _ (hn 0)]
    rw [← mul_eq_zero_iff_left (hn 0),he,S.sum_coprime h3 f hf]
    constructor
    · intro h
      exact ⟨h 0 1,h 1 2⟩
    · rintro ⟨hab,hbc⟩
      have heq (i : Fin 3) : f i = b := by
        fin_cases i
        · exact hab
        · rfl
        · exact hbc.symm
      exact fun i j => (heq i).trans (heq j).symm

theorem Third.sum_zero (T : Third m) : 1 + T.w + T.v = 0 := by
  simpa only [mul_one] using (T.kernel 1 1 1 (B m).one_mem (B m).one_mem
    (B m).one_mem).mpr ⟨rfl,rfl⟩

theorem Third.pair (T : Third m) (hm : 0 < m) (y : ℕ) :
    Block m (y+1) 2 {T.w,T.v} := by
  have hw : T.w ≠ T.v := by simpa only [mul_one] using (T.w_separate 1 (one_pow m)).2
  have hv : T.v ≠ 0 :=
    (show RootColour.IsRoot T.v from ⟨3*m,by omega,T.v_pow⟩).ne_zero
  have hc : ({T.w,T.v} : Finset ℂ).card = 2 := by simp [hw]
  have hs : (∑ z ∈ ({T.w,T.v} : Finset ℂ), ((-1:ℤ) : ℂ)*z) = 1 := by
    simp only [sum_pair hw,Int.cast_neg,Int.cast_one,neg_one_mul]
    linear_combination -T.sum_zero
  refine ⟨hc,?_,fun _ => -1,fun _ _ => by simp,hs,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact T.w_pow
    · exact T.v_pow
  · intro A hA hne
    by_cases he : A = {T.w,T.v}
    · rw [he,hs]
      exact one_ne_zero
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA,he⟩)
    have hpos := card_pos.mpr hne
    obtain ⟨z,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have hz := hA (mem_singleton_self z)
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [T.w_ne_zero,hv]

end Unity.HeightEdges
end
