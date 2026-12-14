module

public import UnityRelations.HeightUpperWords

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

/-! If a normalized block uses an axis, the sum in each row is the
same nonzero element. If it does not, it lies at the previous order. -/

variable {n p : ℕ} {s : Word ℤ}

theorem not_one (h : Block 1 s) : False := by
  rcases at_one h.on h.unique with h0 | ⟨z, hz⟩
  · obtain ⟨a,ha⟩ := h.anchor
    rw [h0] at ha
    exact Multiset.notMem_zero _ ha
  · subst s
    have he : z = 0 := by simpa [coeff, values] using h.vanishing
    exact h.nz (z, 1) (by simp) he

theorem Block.restrict (h : Block (n*p) s) (hsmall : On n s) :
    Block n s := ⟨hsmall, h.unique, h.anchor, h.nz, h.vanishing, h.proper⟩

theorem Block.layer_ne (h : Block (n*p) s) (hnew : ¬ On n s) (S : Slice n p) (i : Fin p) :
    layer S s i ≠ s := by
  intro he
  have hi (u : ℤ × ℂ) (hu : u ∈ s) : (address S u.2).1 = i := by
    have hm : u ∈ layer S s i := he.symm ▸ hu
    exact (Multiset.mem_filter.mp hm).2
  have hpow (u : ℤ × ℂ) (hu : u ∈ s) : (S.u i) ^ n = u.2 ^ n := by
    have ha := address_spec S (h.on u hu)
    rw [hi u hu] at ha
    have hb := congrArg (fun z : ℂ => z ^ n) ha
    simpa only [mul_pow, (address S u.2).2.property, mul_one] using hb
  obtain ⟨a,ha⟩ := h.anchor
  apply hnew
  intro u hu
  rw [← hpow u hu, hpow _ ha]
  exact one_pow _

theorem Block.row_free (h : Block (n*p) s) (hnew : ¬ On n s) (S : Slice n p) (i : Fin p) :
    Unity.Words.Free (values coeff (row S s i)) := by
  have hu := h.proper (layer S s i) (Multiset.filter_le _ _) (h.layer_ne hnew S i)
  have hon : On (n*p) (layer S s i) := fun u h' => h.on _ (Multiset.mem_filter.mp h').1
  have hh := WeightedField.row_free S hon hu i
  simpa [row, layer, Multiset.filter_filter] using hh

theorem Block.row_equal (h : Block (n*p) s) (S : Slice n p) (hn : 0 < n)
    (hp : p.Prime) (hpn : ¬ p ∣ n) (i j : Fin p) :
    (values coeff (row S s i)).sum = (values coeff (row S s j)).sum := by
  have hz := h.vanishing
  rw [rows_sum S coeff h.on] at hz
  exact ((fresh (n*p) hn hp (dvd_refl _) hpn S _
    (fun k => values_mem (fun z => IntermediateField.intCast_mem _ z) (row_on S s k))).mp hz) i j

theorem Block.row_nonzero (h : Block (n*p) s) (hnew : ¬ On n s)
    (S : Slice n p) (hn : 0 < n) (hp : p.Prime) (hpn : ¬ p ∣ n) (i : Fin p) :
    (values coeff (row S s i)).sum ≠ 0 := by
  intro he
  have hzero (j : Fin p) : row S s j = 0 :=
    good_zero ⟨row_on S s j, (h.row_equal S hn hp hpn j i).trans he, h.row_free hnew S j⟩
  have hs : s = 0 := by
    rw [← layer_sum S s]
    exact sum_eq_zero fun j _ => by rw [← row_restore S h.on j, hzero]; simp
  obtain ⟨z, hz⟩ := h.anchor
  rw [hs] at hz
  exact Multiset.notMem_zero _ hz

end Unity.HeightUpper.Scalar
end
