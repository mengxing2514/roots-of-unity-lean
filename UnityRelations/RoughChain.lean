module

public import UnityRelations.RoughBudget
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Close the compression iteration in log-envelope coordinates. The concrete
compression proof supplies the retained records and the terminal lattice
count; this file handles family cardinalities and the numerical summation. -/
namespace Unity.RoughChain

open Finset Real
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 400000

variable {X : Type*}

/-- The children may overlap. The cardinality factor of two covers retention
of half of the parent family after fixing the reference sample. -/
def HalfStep (ok : ℝ → Finset X → Prop) (x y cost : ℝ) : Prop :=
  ∀ F, ok x F → ∃ q : ℕ, ∃ child : Fin q → Finset X,
    ((F.card : ℝ) ≤ 2 * ∑ i, ((child i).card : ℝ)) ∧
    (∀ i, ok y (child i)) ∧ (q : ℝ) ≤ exp cost

/-- Reindex an arbitrary finite record set by a natural palette. -/
theorem halfStep_of_records {ok : ℝ → Finset X → Prop} {x y cost : ℝ}
    {R : Type*}
    (h : ∀ F, ok x F → ∃ (I : Finset R) (child : R → Finset X),
      (F.card : ℝ) ≤ 2 * ∑ i ∈ I, ((child i).card : ℝ) ∧
      (∀ i ∈ I, ok y (child i)) ∧ (I.card : ℝ) ≤ exp cost) :
    HalfStep ok x y cost := by
  classical
  intro F hF
  obtain ⟨I,g,h₁,h₂,h₃⟩ := h F hF
  let e : Fin I.card ≃ I := (finCongr (Fintype.card_coe I).symm).trans (Fintype.equivFin I).symm
  refine ⟨I.card,fun i => g (e i),?_,fun i => h₂ (e i) (e i).property,h₃⟩
  have he := Equiv.sum_comp e (fun j : I => ((g j).card : ℝ))
  rw [he, ← Finset.sum_subtype I (fun _ => Iff.rfl) (fun j => ((g j).card : ℝ))]
  exact h₁

/-- Finite covering implies the additive estimate needed for one step. -/
theorem card_le_twice_sum_of_cover {R : Type*} (I : Finset R) (child : R → Finset X)
    (F G : Finset X) (hhalf : F.card ≤ 2*G.card)
    (hcov : ∀ z ∈ G, ∃ i ∈ I, z ∈ child i) :
    (F.card : ℝ) ≤ 2 * ∑ i ∈ I, ((child i).card : ℝ) := by
  classical
  have hG : G ⊆ I.biUnion child := fun z hz => mem_biUnion.mpr (hcov z hz)
  have hc := (card_le_card hG).trans (Finset.card_biUnion_le (s := I) (t := child))
  exact_mod_cast hhalf.trans (Nat.mul_le_mul_left 2 hc)

theorem halfStep_count {ok : ℝ → Finset X → Prop} {x y cost rest : ℝ}
    (step : HalfStep ok x y cost) (later : ∀ F, ok y F → (F.card : ℝ) ≤ exp rest) :
    ∀ F, ok x F → (F.card : ℝ) ≤ exp (cost+log 2+rest) := by
  intro F hF
  obtain ⟨q,g,h₁,h₂,hq⟩ := step F hF
  have ht : (∑ i : Fin q, ((g i).card : ℝ)) ≤ q * exp rest :=
    (sum_le_sum fun i _ => later (g i) (h₂ i)).trans_eq (by simp [nsmul_eq_mul])
  calc
    _ ≤ 2 * ∑ i : Fin q, ((g i).card : ℝ) := h₁
    _ ≤ 2*((q:ℝ)*exp rest) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ 2*(exp cost*exp rest) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (exp_pos _).le) (by norm_num)
    _ = _ := by rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ) < 2)]; ring

/-- Retention and counting through an arbitrary finite list of stages. -/
theorem iterate (k : ℕ) {ok : ℝ → Finset X → Prop} (x c : ℕ → ℝ) (t : ℝ)
    (step : ∀ i < k, HalfStep ok (x i) (x (i+1)) (c i))
    (last : ∀ F, ok (x k) F → (F.card : ℝ) ≤ exp t) :
    ∀ F, ok (x 0) F →
      (F.card : ℝ) ≤ exp ((∑ i ∈ range k, (c i+log 2))+t) := by
  induction k generalizing x c with
  | zero =>
    simpa using last
  | succ k ih =>
    have hstep : ∀ i < k, HalfStep ok (x (i+1)) (x (i+1+1)) (c (i+1)) :=
      fun i hi => step (i+1) (by omega)
    have htail := ih (fun i => x (i+1)) (fun i => c (i+1)) hstep last
    intro F hF
    rw [Finset.sum_range_succ']
    simpa only [add_assoc,add_left_comm,add_comm] using
      halfStep_count (step 0 (Nat.succ_pos k)) htail F hF

/-- The log cost charged to the successor records (not to half retention). -/
def perStage (n : ℕ) (a H L x : ℝ) : ℝ :=
  (n:ℝ)*a*(RoughBudget.term L 1 x + H*((L+x)*exp (-max L (x/3))) +
    log (2*(n:ℝ))/(n:ℝ))

def terminal (n : ℕ) (a H Y : ℝ) : ℝ :=
  (n:ℝ)*a*(H^2*(log Y)^16/Y + exp (-(log Y)^16))

def finalConstant (a b : ℝ) : ℝ :=
  a * (65763 + (b+4)*(2*log 2+4) + 2*52^16)

/-- The explicit normalized budget closes the finite compression chain.
Here n is the common support size and a is a uniform absolute constant for
the record count and the terminal Gaussian count. -/
theorem exponential {n : ℕ} {h Y H a b x₀ : ℝ} {ok : ℝ → Finset X → Prop}
    (hh : 2 ≤ h) (hlog : 3 ≤ log h) (hH : 0 ≤ H) (hHmax : H ≤ h*(log h)^3)
    (hYmin : h^2*(log h)^50/2 ≤ Y) (hYmax : Y ≤ h^2*(log h)^50)
    (hn : Y ≤ (n:ℝ)) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hx₀ : 0 ≤ x₀) (hxmax : x₀ ≤ b+log (n:ℝ))
    (step : ∀ x, 16*log (log Y) ≤ x →
      HalfStep ok x ((2/3:ℝ)*x) (perStage n a H (log Y) x))
    (last : ∀ x, x < 16*log (log Y) →
      ∀ F, ok x F → (F.card : ℝ) ≤ exp (terminal n a H Y)) :
    ∀ F, ok x₀ F → (F.card : ℝ) ≤ exp (finalConstant a b/(log h)^15 * n) := by
  have hh0 : 0 < h := by linarith
  have hyh : h ≤ Y := by
    have hx50 : (1:ℝ) ≤ (log h)^50 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hx50 (sq_nonneg h)]
  have hL : log h ≤ log Y := log_le_log hh0 hyh
  have hLL : 0 < log (log Y) := log_pos (by linarith)
  have hn0 : 0 < (n:ℝ) := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlog2 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  obtain ⟨k,x,hzero,hrec,hvalid,hstop⟩ := RoughBudget.stopping_path (x0 := x₀) hLL
  have hcount := iterate k x (fun i => perStage n a H (log Y) (x i)) (terminal n a H Y)
    (fun i hi => by rw [hrec i hi]; exact step _ (hvalid i hi)) (last _ hstop)
  rw [hzero] at hcount
  have hbudget := RoughBudget.quantitative_budget hh hlog hH hHmax hYmin hYmax hn hb hx₀ hxmax
    k x hzero hrec hvalid
  dsimp only at hbudget
  intro F hF
  refine (hcount F hF).trans (exp_le_exp.mpr ?_)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hbudget (mul_nonneg hn0.le ha0)).trans_eq ?_)
  swap
  · unfold finalConstant
    ring
  have hhalf : log 2 ≤ ((n:ℝ)*a)*(log 2/(n:ℝ)) := by
    rw [← mul_div_assoc,show (n:ℝ)*a*log 2/(n:ℝ) = a*log 2 by field_simp]
    exact le_mul_of_one_le_left hlog2 ha
  have hin : ∀ i ∈ range k, perStage n a H (log Y) (x i)+log 2 ≤
      ((n:ℝ)*a)*(RoughBudget.term (log Y) 1 (x i) +
        H*((log Y+x i)*exp (-max (log Y) (x i/3))) +
        (log (2*(n:ℝ))+log 2)/(n:ℝ)) := by
    intro i _
    unfold perStage
    rw [add_div,← add_assoc,mul_add]
    linarith only [hhalf]
  refine add_le_add_left (sum_le_sum hin) _ |>.trans_eq ?_
  unfold terminal
  simp only [mul_add,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  ring

end
end Unity.RoughChain
