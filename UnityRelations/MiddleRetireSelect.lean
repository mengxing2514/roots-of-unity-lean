module

public import UnityRelations.MiddleRoutesChoose

/-! Finite weighted choices for positive lengths and finite fibres. -/

@[expose] public section
noncomputable section
namespace Unity.MiddleRetire
open Finset
open scoped Classical

variable {α β : Type}

/-- Only labels occurring on the current family need to be charged. -/
private theorem pick [DecidableEq β] (s : Finset α) (hs : s.Nonempty) (f : α → β) (w : β → ℝ)
    (hw : ∀ i ∈ s.image f, 0 < w i) (ht : ∑ i ∈ s.image f, w i ≤ 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ i, (∀ x ∈ t, f x = i) ∧
      Real.log s.card ≤ Real.log t.card + (-Real.log (w i)) := by
  let E := s.image f
  let g : α → E := fun x =>
    if h : x ∈ s then ⟨f x,mem_image_of_mem f h⟩
    else ⟨f hs.choose,mem_image_of_mem f hs.choose_spec⟩
  have hg (x : α) (hx : x ∈ s) : (g x).val = f x := by simp [g,hx]
  have hsum : ∑ i : E, w i ≤ 1 := by rw [sum_coe_sort]; exact ht
  obtain ⟨t,hsub,htn,i,he,hprice⟩ := MiddleRoutes.choose s hs g
    (fun i => w i.val) (fun i => hw i.val i.property) hsum
  exact ⟨t,hsub,htn,i.val,fun x hx => (hg x (hsub hx)).symm.trans
    (congrArg Subtype.val (he x hx)),hprice⟩

private theorem geom (n : ℕ) : ∑ i ∈ range n, ((2 : ℝ)⁻¹)^i ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ]
    rw [← sum_mul,pow_zero]
    linarith only [ih]

private theorem masses (E : Finset ℕ) (h : 0 ∉ E) : ∑ i ∈ E, ((2 : ℝ)⁻¹)^i ≤ 1 := by
  let F := insert 0 E
  have hsub : F ⊆ range (F.sup id + 1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have hh := (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => ((2 : ℝ)⁻¹)^i) (fun _ _ _ => by positivity)).trans (geom _)
  unfold F at hh
  rw [sum_insert h,pow_zero] at hh
  linarith only [hh]

theorem pick_length (s : Finset α) (hs : s.Nonempty) (f : α → ℕ)
    (hpos : ∀ x ∈ s, 0 < f x) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ n, (∀ x ∈ t, f x = n) ∧
      Real.log s.card ≤ Real.log t.card + (n : ℝ) * Real.log 2 := by
  have h0 : 0 ∉ s.image f := by
    intro h
    obtain ⟨x,hx,hx0⟩ := mem_image.mp h
    exact (hpos x hx).ne' hx0
  obtain ⟨t,ht,htn,n,he,hprice⟩ :=
    pick s hs f (fun i => ((2 : ℝ)⁻¹)^i) (fun _ _ => by positivity) (masses _ h0)
  exact ⟨t,ht,htn,n,he,by simpa only [Real.log_pow,Real.log_inv,mul_neg,neg_neg] using hprice⟩

theorem pick_roots [DecidableEq β] (s : Finset α) (hs : s.Nonempty) (f : α → β) {C ρ : ℝ} {n : ℕ}
    (hc : 1 ≤ C) (hr : 1 ≤ ρ) (hb : ((s.image f).card : ℝ) ≤ C^(2*n)*ρ^n) :
    ∃ v ⊆ s, v.Nonempty ∧ ∃ b, (∀ x ∈ v, f x = b) ∧
      Real.log s.card ≤ Real.log v.card + (n : ℝ) * (Real.log ρ + 2 * Real.log C) := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  have hρ : 0 < ρ := zero_lt_one.trans_le hr
  have ht : (∑ _ ∈ s.image f, (C^(2*n)*ρ^n)⁻¹) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hb
  obtain ⟨v,hv,hvn,b,he,hprice⟩ :=
    pick s hs f (fun _ => (C^(2*n)*ρ^n)⁻¹) (fun _ _ => by positivity) ht
  refine ⟨v,hv,hvn,b,he,?_⟩
  rw [Real.log_inv,neg_neg,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hprice
  linarith only [hprice]

end Unity.MiddleRetire
end
