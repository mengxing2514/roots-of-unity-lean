module

public import UnityRelations.RoughRows
public import UnityRelations.RoughRowsChoose
public import UnityRelations.RoughModuli
public import UnityRelations.VariableCounting
public import UnityRelations.RowSampling

/-!
# Length cutoff with fixed first projection

First count the choices of an independent subset at the second cutoff.
For a fixed subset, count the exceptional roots, then the lengths of the
remaining rows. Their values satisfy a common affine constraint.
-/

@[expose] public section
noncomputable section
namespace Unity.RationalFibres
open Finset Unity.RoughRows Unity.RoughModuli Unity.RoughConnected
open scoped Classical

variable {P : Set ℕ} {k N n d₀ : ℕ} {C ρ : ℝ} {B S : Finset ℂ}

theorem lengths (hn : 0 < n) (hd : 0 < d₀) (hc : n.Coprime d₀)
    (hB : LinearIndepOn ℚ id (B : Set ℂ)) (hb : B.card ≤ N) (hk : k ≤ N)
    (h : RowSpace.Bound C d₀ ρ) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (E : Multiset ℂ) (F : Finset (Multiset ℂ))
    (hf : ∀ M ∈ F, Valid n d₀ M ∧ outside n d₀ B M = E)
    (hl : ∀ M ∈ F, M.card = k) :
    (F.card : ℝ) ≤ 4^N * (C^(2*k+1) * ρ^k) := by
  have hc₀ := zero_le_one.trans hC
  have hr₀ := zero_le_one.trans hρ
  refine RoughTree.fibres F (multiplicity n d₀ B) (by positivity) ?_ ?_
  · have ha : (F.image (multiplicity n d₀ B)).card ≤ 4^N := by
      apply VariableCounting.lengths B N _ hb
      intro u hu
      obtain ⟨M, hM, rfl⟩ := mem_image.mp hu
      have he := length_eq n d₀ B M
      rw [hl M hM] at he
      omega
    exact_mod_cast ha
  · intro u _
    refine count_uniform hn hd hc hB h hC hρ E u _ ?_ (fun M hM => hl M (mem_filter.mp hM).1)
    intro M hM
    obtain ⟨hm, he⟩ := mem_filter.mp hM
    exact ⟨(hf M hm).1, (hf M hm).2, he⟩

def Above (P : Set ℕ) (N : ℕ) (S : Finset ℂ) (M : Multiset ℂ) : Prop :=
  ∀ z ∈ M, z ^ ((a P N * b P N) * d P N) = 1 ∧ proj (a P N * b P N) (d P N) z ∈ S

theorem exceptions (hN : 2 ≤ N) (hk : k ≤ N) (hs : S.card ≤ N)
    (hB : LinearIndepOn ℚ id (B : Set ℂ)) (hb : B.card ≤ N)
    (h : RowSpace.Bound C (b P N * d P N) ρ) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (F : Finset (Multiset ℂ)) (hf : ∀ M ∈ F, Above P N S M)
    (hv : ∀ M ∈ F, Valid (a P N) (b P N * d P N) M) (hl : ∀ M ∈ F, M.card = k)
    (ho : ∀ M ∈ F, ((outside (a P N) (b P N * d P N) B M).card : ℝ) ≤
      RoughExceptions.delta N * N) :
    (F.card : ℝ) ≤ Real.exp 16 ^ N * (4^N * (C^(2*k+1) * ρ^k)) := by
  have hc₀ := zero_le_one.trans hC
  have hr₀ := zero_le_one.trans hρ
  refine RoughTree.fibres F (outside (a P N) (b P N * d P N) B) (by positivity)
    (count_outside P hN hs F (fun _ => B) hf ho) ?_
  intro E _
  refine lengths (a_pos P N) (Nat.mul_pos (b_pos P N) (d_pos P N)) (coprime_a_bd P N)
    hB hb hk h hC hρ E _ ?_ (fun M hM => hl M (mem_filter.mp hM).1)
  exact fun M hM => ⟨hv M (mem_filter.mp hM).1, (mem_filter.mp hM).2⟩

theorem projected (hN : 2 ≤ N) (hY : 2 < Y N) (hk : k ≤ N) (hs : S.card ≤ N)
    (h : RowSpace.Bound C (b P N * d P N) ρ) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (F : Finset (Multiset ℂ)) (hf : ∀ M ∈ F, Above P N S M)
    (hv : ∀ M ∈ F, Valid (a P N) (b P N * d P N) M) (hl : ∀ M ∈ F, M.card = k) :
    (F.card : ℝ) ≤ 2^N * (Real.exp 16 ^ N * (4^N * (C^(2*k+1) * ρ^k))) := by
  have hc₀ := zero_le_one.trans hC
  have hr₀ := zero_le_one.trans hρ
  choose! pick hsub hind hsmall using fun M hM =>
    choose_basis P hN hY hs ((hl M hM).le.trans hk) (hf M hM)
  let A₀ := S.image (proj (a P N) (b P N))
  have ha : A₀.card ≤ N := card_image_le.trans hs
  refine RoughTree.fibres F pick (by positivity) ?_ ?_
  · have hle : (F.image pick).card ≤ 2^N := by
      calc
        _ ≤ A₀.powerset.card := by
          apply card_le_card
          intro B hB
          obtain ⟨M, hM, rfl⟩ := mem_image.mp hB
          exact mem_powerset.mpr (hsub M hM)
        _ ≤ 2^N := by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) ha
    exact_mod_cast hle
  · intro B hB
    obtain ⟨M₀, hm₀, rfl⟩ := mem_image.mp hB
    refine exceptions hN hk hs (hind M₀ hm₀) ((card_le_card (hsub M₀ hm₀)).trans ha) h hC hρ _
      (fun M hM => hf M (mem_filter.mp hM).1) (fun M hM => hv M (mem_filter.mp hM).1)
      (fun M hM => hl M (mem_filter.mp hM).1) ?_
    intro M hM
    rw [← (mem_filter.mp hM).2]
    exact hsmall M (mem_filter.mp hM).1

end Unity.RationalFibres
