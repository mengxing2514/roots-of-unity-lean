module

public import UnityRelations.InitialModelDefs
public import UnityRelations.CorrelationInitial

@[expose] public section

/-!
# The estimate before any axes are adjoined

At order one all root labels are one. Recording just the positive multiplicity
of each label is injective, even when different labels have equal values.
For a nonzero target each word has at least one occurrence, so halving the
parameter pays for division by the mass at zero.
-/

namespace Unity.InitialModel

open Unity.Correlation Unity.WeightedField
open scoped Classical

noncomputable section

variable {ι : Type}

private def code (s : Word ι) : Config ι :=
  fun i => ((s.map Prod.fst).count i, 0)

private theorem recover {s : Word ι} (hs : On 1 s) :
    (s.map Prod.fst).map (fun i => (i, (1 : ℂ))) = s := by
  rw [Multiset.map_map]
  refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
  intro x hx
  have h : x.2 = 1 := by simpa using hs x hx
  exact Prod.ext rfl h.symm

private theorem code_inj {s u : Word ι} (hs : On 1 s) (hu : On 1 u)
    (h : code s = code u) : s = u := by
  have he : s.map Prod.fst = u.map Prod.fst :=
    Multiset.ext.mpr fun i => congrArg Prod.fst (congrFun h i)
  exact (recover hs).symm.trans ((congrArg (Multiset.map fun i => (i, (1 : ℂ))) he).trans
    (recover hu))

variable (a : ι → ℂ) [Fintype ι]

private theorem sum_by_count (m : Multiset ι) :
    (∑ i, m.count i • a i) = (m.map a).sum := by
  rw [Finset.sum_multiset_map_count]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have hn : i ∉ m := fun h => hi (Multiset.mem_toFinset.mpr h)
  simp [Multiset.count_eq_zero_of_notMem hn]

variable [Nonempty ι] {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 8)

private theorem value_code {s : Word ι} (hs : On 1 s) :
    emb a ht hu (value (model a ht hu).a (code s)) = (values a s).sum := by
  have he : (s.map Prod.fst).map a = values a s := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro x hx
    have h : x.2 = 1 := by simpa using hs x hx
    simp only [Function.comp_apply, h, mul_one]
  change emb a ht hu (∑ i : ι, (((s.map Prod.fst).count i : ℤ) - ↑(0 : ℕ)) •
    (model a ht hu).a i) = _
  simp only [Nat.cast_zero, sub_zero, Nat.cast_smul_eq_nsmul, map_sum, map_nsmul, emb_label]
  exact (sum_by_count a (s.map Prod.fst)).trans (congrArg Multiset.sum he)

private theorem weight_code (s : Word ι) :
    weight (model a ht hu).t (code s) = (t / Fintype.card ι) ^ s.card := by
  change (∏ i : ι, (t / Fintype.card ι) ^ ((s.map Prod.fst).count i + 0)) = _
  simp only [Nat.add_zero]
  rw [Finset.prod_pow_eq_pow_sum,
    Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i), Multiset.card_map]

private theorem before_normalizing {β : ℂ} {A : Finset (Word ι)}
    (ha : ∀ s ∈ A, Good 1 a β s)
    {v : (model a ht hu).G} (hv : emb a ht hu v = β) :
    (∑ s ∈ A, (t / Fintype.card ι) ^ s.card) ≤
      F (model a ht hu).a (model a ht hu).t v := by
  let M := model a ht hu
  let g : Config ι → ℝ := fun u => if value M.a u = v then weight M.t u else 0
  have hsum : Summable g := summable_restrict
    (summable_weight M.t_nonneg M.t_lt_one) (fun u => value M.a u = v)
  have hi : Set.InjOn code (A : Set (Word ι)) :=
    fun s hs u hu' h => code_inj (ha s hs).1 (ha u hu').1 h
  have hg (s) (hs : s ∈ A) : g (code s) = (t / Fintype.card ι) ^ s.card := by
    have he : value M.a (code s) = v := by
      apply emb_injective a ht hu
      exact (value_code a ht hu (ha s hs).1).trans ((ha s hs).2.1.trans hv.symm)
    dsimp only [g]
    split
    · exact weight_code a ht hu s
    · next h => exact (h he).elim
  calc
    _ = ∑ s ∈ A, g (code s) := Finset.sum_congr rfl fun s hs => (hg s hs).symm
    _ = ∑ u ∈ A.image code, g u := (Finset.sum_image hi).symm
    _ ≤ ∑' u, g u := hsum.sum_le_tsum _ (by
      intro u _
      dsimp only [g]
      split
      · exact weight_nonneg M.t_nonneg u
      · exact le_rfl)
    _ = _ := rfl

theorem zero_mass_le :
    F (model a ht hu).a (model a ht hu).t 0 ≤ 2 := by
  let M := model a ht hu
  have ht' : ∀ i, M.t i ≤ 1 / 2 := weight_le_half a ht hu
  have hsum := tsum_F_le_exp M.a M.t_nonneg ht'
  have htotal : (∑ i, M.t i) = t := total_weight a ht hu
  rw [htotal] at hsum
  have hone := (summable_F M.a M.t_nonneg M.t_lt_one).le_tsum 0
    (fun x _ => F_nonneg M.a M.t_nonneg x)
  refine hone.trans (hsum.trans ?_)
  refine (Real.exp_monotone (show 4 * t ≤ 1 / 2 by linarith)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- The order-one base case. The hypothesis on the target allows it to be
specified in the ambient complex numbers and compared after embedding. -/
theorem base {β : ℂ} {A : Finset (Word ι)} (ha : ∀ s ∈ A, Good 1 a β s)
    {v : (model a ht hu).G} (hv : emb a ht hu v = β) :
    (∑ s ∈ A, (t / 2 / Fintype.card ι) ^ s.card) ≤ (model a ht hu).f v := by
  let M := model a ht hu
  by_cases hzero : v = 0
  · subst v
    have hβ : β = 0 := hv.symm.trans (map_zero _)
    have hsub : A ⊆ ({0} : Finset (Word ι)) := by
      intro s hs
      apply Finset.mem_singleton.mpr
      by_contra hne
      have hval : values a s ≠ 0 := fun h => hne (Multiset.map_eq_zero.mp h)
      exact (ha s hs).2.2 _ le_rfl hval ((ha s hs).2.1.trans hβ)
    change _ ≤ f M.a M.t 0
    rw [f_zero M.a M.t_nonneg M.t_lt_one]
    calc
      _ ≤ ∑ s ∈ ({0} : Finset (Word ι)), (t / 2 / Fintype.card ι) ^ s.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  · have hβ : β ≠ 0 := by
      intro h
      exact hzero (emb_injective a ht hu (hv.trans (h.trans (map_zero _).symm)))
    have hpos : 0 < F M.a M.t 0 :=
      lt_of_lt_of_le zero_lt_one (one_le_F_zero M.a M.t_nonneg M.t_lt_one)
    change _ ≤ F M.a M.t v / F M.a M.t 0
    apply (le_div_iff₀ hpos).2
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) (before_normalizing a ht hu ha hv)
    intro s hs
    have hs1 : 1 ≤ s.card := by
      by_contra h
      have hs0 : s = 0 := Multiset.card_eq_zero.mp (by omega)
      have he := (ha s hs).2.1
      rw [hs0] at he
      exact hβ (by simpa [values] using he.symm)
    have hpow : (2 : ℝ) ≤ 2 ^ s.card := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs1
    have hmass : F M.a M.t 0 ≤ 2 ^ s.card := (zero_mass_le a ht hu).trans hpow
    rw [div_right_comm t 2, div_pow]
    exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans
      (div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ s.card ≠ 0)).le

end

end Unity.InitialModel
