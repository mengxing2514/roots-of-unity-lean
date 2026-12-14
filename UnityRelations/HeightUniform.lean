module

public import UnityRelations.HeightAssembly
public import UnityRelations.HeightLayers
public import UnityRelations.LeafEstimate
public import UnityRelations.LeafGeometry
public import UnityRelations.HeightTail
public import UnityRelations.HeightResult

/-!
# Uniformity of the height cutoff

The binary scale is chosen only after fixing the constants in the
rational row bound and in the geometry of the high primes. A single
choice then works for every length and every allowed coefficient height.
-/

@[expose] public section
noncomputable section
namespace Unity.HeightUniform
open Unity.HeightModuli Unity.LeafSelect Unity.MiddleGoal Real

theorem choose_constants {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      K' B C + 3 ≤ A ∧
      12*A + log (400 * exp 1) + K' B C ≤ K ∧
      log (400 * exp 1) + (log 2 + 2 * log B) + 12*A + 8 ≤ K ∧
      1 + 12 * log (800 * exp 1) ≤ K := by
  let A := K' B C + 3
  let X := 12*A + log (400 * exp 1) + K' B C
  let Y₁ := log (400 * exp 1) + (log 2 + 2 * log B) + 12*A + 8
  let Z := 1 + 12 * log (800 * exp 1)
  have ha : 0 ≤ A := by unfold A; linarith [one_le_K' hB hC]
  exact ⟨A, max (max 0 X) (max Y₁ Z), ha, (le_max_left _ _).trans (le_max_left _ _),
    le_rfl, (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

theorem uniform_node : HeightAssembly.UniformNode := by
  obtain ⟨C, hC, P₀, hg⟩ := LeafGeometry.bound
  obtain ⟨B, hB, hb⟩ := RowSampling.bound
  obtain ⟨A, K, ha, hk, hA, hK₁, hK₂, hK₃⟩ := choose_constants hB hC
  refine ⟨A, K, ha, hk, max 1 P₀, ?_⟩
  intro r hr H N hh hH _
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  let P : ℕ := 2^r
  have hP : 2 ≤ P := LeafBook.Batch.power_ge hr₁
  have hP₀ : P₀ ≤ P := ((le_max_right _ _).trans hr).trans Nat.lt_two_pow_self.le
  have hρ := RowSampling.one_le_ratio _ (d_pos P N)
  have hρ' : log ((d P N : ℝ) / (d P N).totient) ≤
      log (400 * exp 1) + log (log (2 * (P : ℝ))) := by
    have hd := HeightModuli.ratio hP (one_dvd (m P N))
    rw [one_mul] at hd
    have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
    have hlog := Real.log_pos (by linarith : (1:ℝ) < 2 * P)
    rw [← Real.log_mul (by positivity) hlog.ne']
    exact Real.log_le_log (zero_lt_one.trans_le hρ) hd
  have hl : Leaf A (K + log (log (2 * (P:ℝ)))) r H (n P N) (d P N) := by
    apply LeafEstimate.leaf hr₁ (hg P hP₀) hC (hb _ (d_pos P N)) hB hρ
      (n_squarefree P N) (d_squarefree P N) (coprime_nd P N)
      (high_range P N) (low_range P N) (log_d P N) hh hH hA
    linarith only [hK₁,hρ']
  have hu : Node A (K + log (log (2*(P:ℝ)))) (1+12*log (800*exp 1)) r H
      (n P N) (m P N) (d P N) := by
    intro α τ _ U
    exact HeightLayers.layers (N := N) hr₁ ha hB hb
      (K := K + log (log (2 * (P:ℝ)))) (by linarith only [hK₂]) hl U
  intro α τ _ U
  exact HeightLayers.mono hu hK₃ U

theorem height : HeightResult.HeightEstimate :=
  HeightTail.upper (HeightAssembly.to_tail uniform_node)

end Unity.HeightUniform
