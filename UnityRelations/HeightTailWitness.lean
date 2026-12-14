module

public import UnityRelations.HeightTailRows

/-! The labelled rows retain the original integers. The last coefficient
sets the single target shared by the rows. -/

@[expose] public section
noncomputable section

namespace Unity.HeightTail
open Finset Unity.RoughConnected Unity.Variable
open scoped Classical

variable {a b d k H : ℕ} {z : Fin (k+1) → ℂ} {c : Fin (k+1) → ℤ} {T : Multiset ℂ}

def letter (a b d : ℕ) (z : Fin (k+1) → ℂ) (c : Fin (k+1) → ℤ) (j : Fin k) :
    MiddleScan.Letter := (rest a b d (z j.castSucc), c j.castSucc)

def labelled (a b d : ℕ) (z : Fin (k+1) → ℂ) (c : Fin (k+1) → ℤ) (u : ℂ) :
    MiddleScan.Row := (positions a b d z u).val.map (letter a b d z c)

theorem labelled_map (a b d : ℕ) (B : Finset ℂ) (z : Fin (k+1) → ℂ)
    (c : Fin (k+1) → ℤ) (i : B) :
    (labelled a b d z c i.val).map Prod.fst = packet a b d B z i := by
  rw [labelled, Multiset.map_map]
  rfl

theorem letter_bounds (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hr : ∀ i, z i ^ (a*b*d) = 1) (hc : ∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ H) (u : ℂ) :
    ∀ t ∈ labelled a b d z c u,
      t.1 ^ (b*d) = 1 ∧ 0 < t.2.natAbs ∧ t.2.natAbs ≤ H := by
  intro t ht
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ht
  exact ⟨rest_pow hab hd (hr j.castSucc), Int.natAbs_pos.mpr (hc j.castSucc).1, (hc j.castSucc).2⟩

theorem value_subset (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hr : ∀ i, z i ^ (a*b*d) = 1) (c : Fin (k+1) → ℤ) {u : ℂ} {J : Finset (Fin k)}
    (hs : J ⊆ positions a b d z u) :
    u * MiddleScan.value (J.val.map (letter a b d z c)) =
      ∑ i ∈ J, (c i.castSucc : ℂ) * z i.castSucc := by
  have he : MiddleScan.value (J.val.map (letter a b d z c)) =
      ∑ i ∈ J, (c i.castSucc : ℂ) * rest a b d (z i.castSucc) := by
    rw [MiddleScan.value, Multiset.map_map, sum_eq_multiset_sum]
    rfl
  rw [he, mul_sum]
  apply sum_congr rfl
  intro j hj
  have ht : tag a b d (z j.castSucc) = u := (mem_filter.mp (hs hj)).2
  rw [mul_left_comm, ← ht, tag_mul_rest hab hd (hr j.castSucc)]

theorem labelled_free (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hr : ∀ i, z i ^ (a*b*d) = 1) (hmin : Minimal (fun i => (c i : ℂ) * z i))
    (u : ℂ) : MiddleScan.NoZero (labelled a b d z c u) := by
  intro V hv hne hz
  obtain ⟨L, R, hLR, rfl⟩ := RowSpace.split_map (letter a b d z c) hv
  have hL : L ≤ (positions a b d z u).val := hLR.symm ▸ le_self_add
  let J : Finset (Fin k) := ⟨L, Multiset.nodup_of_le hL (positions a b d z u).nodup⟩
  have hJ : J.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact hne (Multiset.map_eq_zero.mpr (show L = 0 from val_eq_zero.mpr he))
  have hproper : J.map Fin.castSuccEmb ≠ univ := by
    intro he
    obtain ⟨i, _, hi⟩ := mem_map.mp (show Fin.last k ∈ J.map Fin.castSuccEmb by rw [he]; simp)
    exact Fin.castSucc_ne_last i hi
  have h := hmin.2 (J.map Fin.castSuccEmb) (map_nonempty.mpr hJ) hproper
  rw [sum_map] at h
  apply h
  have hs : J ⊆ positions a b d z u := val_le_iff.mp hL
  apply (value_subset hab hd hr c hs).symm.trans
  change u * MiddleScan.value (L.map (letter a b d z c)) = 0
  rw [hz, mul_zero]

theorem labelled_total (hab : a.Coprime b) (hd : (a*b).Coprime d)
    (hr : ∀ i, z i ^ (a*b*d) = 1) (hn : Normalized z)
    (hmin : Minimal (fun i => (c i : ℂ) * z i)) (he : coarse a b d z = T) :
    (∑ i : tags a b T, i.val * MiddleScan.value (labelled a b d z c i.val)) =
      -(c (Fin.last k) : ℂ) := by
  have hs := hmin.1
  rw [Fin.sum_univ_castSucc, hn (Fin.last k) rfl, mul_one] at hs
  apply Eq.trans _ (eq_neg_of_add_eq_zero_left hs)
  rw [← sum_positions he]
  exact sum_congr rfl fun i _ => value_subset hab hd hr c (Subset.refl (positions a b d z i.val))

end Unity.HeightTail
