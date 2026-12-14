module

public import UnityRelations.MarkedDefs
public import UnityRelations.SplitWords
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Joining prime rows and controlling their nonempty zero subsums. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Unity.CyclotomicSlice
open scoped Classical

variable {n d : ℕ}

/-- A decomposition with the old group in row zero. -/
structure Frame (n d : ℕ) where
  S : Slice n (d + 1)
  base : S.u 0 = 1
  pos : 0 < n
  even : Even n
  fresh : ¬ (d + 1) ∣ n
  j : Fin d

/-- Multiply every occurrence by the same scalar. -/
def scale (b : ℂ) (s : Multiset ℂ) := s.map (fun z => b * z)

theorem scale_sum (b : ℂ) (s : Multiset ℂ) : (scale b s).sum = b * s.sum := by
  simpa [scale] using Multiset.sum_map_mul_left (a := b) (s := s) (f := id)

theorem scale_cancel {b : ℂ} (hb : b ≠ 0) (s : Multiset ℂ) :
    scale b⁻¹ (scale b s) = s := by
  simp only [scale, Multiset.map_map, Function.comp_def, inv_mul_cancel_left₀ hb,
    Multiset.map_id']

theorem scale_inj {b : ℂ} (hb : b ≠ 0) : Function.Injective (scale b) :=
  Function.LeftInverse.injective (scale_cancel hb)

theorem scale_le {b : ℂ} (hb : b ≠ 0) {t s : Multiset ℂ} (h : t ≤ scale b s) :
    scale b⁻¹ t ≤ s := by
  exact (Multiset.map_le_map h).trans (scale_cancel hb s).le

theorem scale_free {b : ℂ} (hb : b ≠ 0) {s : Multiset ℂ} (hf : Free s) :
    Free (scale b s) := by
  intro t ht hne hz
  apply hf _ (scale_le hb ht) (fun he => hne (Multiset.map_eq_zero.mp he))
  rw [scale_sum, hz, mul_zero]

theorem scale_on {b : ℂ} (hb : b ^ n = 1) {s : Multiset ℂ} (hs : OnRoots n s) :
    OnRoots n (scale b s) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  rw [mul_pow, hb, hs x hx, one_mul]

theorem scale_nodup {b : ℂ} (hb : b ≠ 0) {s : Multiset ℂ} (hs : s.Nodup) :
    (scale b s).Nodup := hs.map (mul_right_injective₀ hb)

theorem free_sub {s t : Multiset ℂ} (hs : Free s) (ht : t ≤ s) : Free t :=
  fun a ha => hs a (ha.trans ht)

theorem on_sub {s t : Multiset ℂ} (hs : OnRoots n s) (ht : t ≤ s) : OnRoots n t :=
  fun z hz => hs z (Multiset.mem_of_le ht hz)

theorem rows_le (D : Frame n d) {s t : Multiset ℂ} (h : t ≤ s) (i : Fin (d + 1)) :
    rows D.S t i ≤ rows D.S s i := by
  obtain ⟨v, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [rows_add, Pi.add_apply]
  exact Multiset.le_add_right _ _

/-- A repeated root in the join would give two copies in its unique row. -/
theorem join_nodup (D : Frame n d) {r : Fin (d + 1) → Multiset ℂ}
    (hr : ∀ i, OnRoots n (r i)) (hd : ∀ i, (r i).Nodup) :
    (joinRows D.S r).Nodup := by
  apply Multiset.nodup_iff_le.mpr
  intro z hle
  have hz : z ^ (n * (d + 1)) = 1 :=
    joinRows_on D.S hr z (Multiset.mem_of_le hle (Multiset.mem_cons_self _ _))
  obtain ⟨i, x, he⟩ : ∃ i x, D.S.e.symm ⟨z, hz⟩ = (i, x) :=
    ⟨_, _, rfl⟩
  have ht := rows_le D hle i
  rw [rows_joinRows D.S hr] at ht
  apply Multiset.nodup_iff_le.mp (hd i) x.val
  have hx : rowEntry D.S i z = some x.val := by simp [rowEntry, hz, he]
  simpa only [rows, Multiset.filterMap_cons_some _ _ _ hx, Multiset.filterMap_zero] using ht

theorem join_free (D : Frame n d) {r : Fin (d + 1) → Multiset ℂ}
    (hr : ∀ i, OnRoots n (r i)) (hf : ∀ i, Free (r i))
    (hcut : ∀ t : Fin (d + 1) → Multiset ℂ, (∀ i, t i ≤ r i) →
      (∀ i j, (t i).sum = (t j).sum) → (t 0).sum = 0) :
    Free (joinRows D.S r) := by
  intro t ht hne hz
  have ht' := on_sub (joinRows_on D.S hr) ht
  have hle (i) : rows D.S t i ≤ r i := by
    simpa only [rows_joinRows D.S hr] using rows_le D ht i
  have hmem (i) : (rows D.S t i).sum ∈ B n :=
    (B n).multiset_sum_mem _ fun z h => mem_B D.pos ⟨z, rows_on D.S ht' i z h⟩
  have heq := (D.S.sum_coprime D.fresh _ hmem).mp ((rows_sum D.S ht').symm.trans hz)
  have h0 := hcut _ hle heq
  have ht0 (i) : rows D.S t i = 0 := by
    by_contra hn
    exact hf i _ (hle i) hn ((heq i 0).trans h0)
  apply hne
  rw [← joinRows_rows D.S ht']
  simp [joinRows, ht0]

/-- The first row contributes one in addition to the common coefficient. -/
theorem join_one (D : Frame n d) (r : Fin (d + 1) → Multiset ℂ)
    {b : ℂ} (hb : b ∈ B n)
    (h0 : (r 0).sum = 1 + b) (ht : ∀ i : Fin d, (r i.succ).sum = b) :
    (joinRows D.S r).sum = 1 := by
  have hsum := (D.S.sum_coprime D.fresh (fun _ => b) (fun _ => hb)).mpr (fun _ _ => rfl)
  rw [Fin.sum_univ_succ, D.base, one_mul] at hsum
  rw [joinRows_sum, Fin.sum_univ_succ, D.base, one_mul, h0, add_assoc]
  simp only [ht, hsum, add_zero]

def withHead (a : Multiset ℂ) (v : Fin d → Multiset ℂ) : Fin (d + 1) → Multiset ℂ :=
  Fin.cases a v

@[simp] theorem withHead_zero (a : Multiset ℂ) (v : Fin d → Multiset ℂ) :
    withHead a v 0 = a := rfl

@[simp] theorem withHead_succ (a : Multiset ℂ) (v : Fin d → Multiset ℂ) (i : Fin d) :
    withHead a v i.succ = v i := Fin.cases_succ ..

/-- The first nonzero row distinguishes new words from old ones. -/
def signature (D : Frame n d) (s : Multiset ℂ) : ℂ := (rows D.S s D.j.succ).sum

theorem signature_old (D : Frame n d) {s : Multiset ℂ} (h : OnRoots n s) :
    signature D s = 0 := by
  let r : Fin (d + 1) → Multiset ℂ := withHead s fun _ => 0
  have hr (i) : OnRoots n (r i) := by
    refine Fin.cases h ?_ i
    intro j
    simp [r, OnRoots]
  have he : joinRows D.S r = s := by
    simp [joinRows, Fin.sum_univ_succ, r, D.base]
  unfold signature
  rw [← he, rows_joinRows D.S hr]
  simp [r]

end Unity.Marked
end
