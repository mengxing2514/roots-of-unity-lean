import UniformCount.TallyCount
import UniformCount.TallyDecoder

/-!
# From a finite experiment at each level to the factorial bound

The experiment, the observed value types, and the two mask index sets may
vary with the level. The data below still require the structural inequalities
on ranks, cuts, prediction and collision costs and the decoding implication.
The level summation and both mask entropy estimates are consequences.
-/

noncomputable section
namespace UniformCount.Tally

open Real

/-- Information needed at a single level. The level index is j, the normalized
entropy is h and the node costs of this and the next level are K and K'. -/
structure Layer (N j : ℕ) (Q d h K K' : ℝ) where
  Ω : Type
  α : Type
  β : Type
  γ : Type
  ι : Type
  κ : Type
  [fi : Fintype ι]
  [fk : Fintype κ]
  s : Finset Ω
  nonempty : s.Nonempty
  W : Ω → α
  z : Ω → β
  q : Ω → γ
  x : Ω → ι → Bool
  y : Ω → κ → Bool
  zero : Ω → Fin N → Bool
  rep : Ω → ι → Bool
  decodes : Decodes s W z q x y zero rep
  size₁ : (Fintype.card ι : ℝ) ≤ d
  size₂ : (Fintype.card κ : ℝ) ≤ d
  a : ℝ
  b : ℝ
  a' : ℝ
  b' : ℝ
  fees : Fees K a b
  fees' : Fees K' a' b'
  quotient : UniformCount.cond s q z ≤ a
  T : ℝ
  T' : ℝ
  entropy : T = UniformCount.cond s W z
  excess : (N : ℝ) + d * h = T
  drop : T - T' ≤ K
  r : ℝ
  r' : ℝ
  rank : r = T - a + b
  rank' : r' = T' - a' + b'
  c : ℝ
  cut : T' ≤ 2 * a + r - c
  cross : ℝ
  cross_le : cross ≤ 2 * c
  i : ℝ
  intersection : T' - a - a' ≤ i
  adj : ℝ
  adjacent : adj ≤ 3 * ((r-i) + (r'-i))
  first : mean s (fun w => ones (x w)) ≤ 4 * adj + cross
  V : ℝ
  fair : V ≤ 3 * b + c
  loss : ℝ
  second : mean s (fun w => ones (y w)) ≤ 2 * V + loss
  collision : loss ≤ Q / (2 : ℝ)^j * d

theorem Layer.step {N j : ℕ} {Q d h K K' : ℝ} (L : Layer N j Q d h K K') :
    d * h ≤ 180 * K + 7600 * (K + K') +
      (4 + η * j) * (7600 * (K + K') + 3300 * K + Q / (2 : ℝ)^j * d) +
      4 * maskProb j * d := by
  let fi := L.fi
  let fk := L.fk
  obtain ⟨_, _, hu, _, hv⟩ := layer_costs L.fees L.fees' L.drop L.rank L.rank' L.cut
    L.cross_le L.intersection L.adjacent L.first L.fair L.second
  exact decoded_step L.nonempty L.decodes L.size₁ L.size₂ (L.excess.trans L.entropy)
    (L.quotient.trans L.fees.quotient) hu (hv.trans (add_le_add le_rfl L.collision))

/-- A fixed collision constant always admits a suitable finite starting level. -/
theorem exists_start (Q : ℝ) : ∃ t : ℕ, 1 ≤ t ∧ Q ≤ (2 : ℝ)^t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Q (by norm_num : (1 : ℝ) < 2)
  refine ⟨n+1, Nat.succ_pos n, hn.le.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)

/-- Remaining hypotheses on an experiment of common order m with M
normalized solutions. In particular the data include the inequality (1)
and the conditional laws used at each level. -/
structure Experiment (k m M t : ℕ) (Q : ℝ) where
  N : ℕ
  J : ℕ
  d : ℝ
  Y : ℝ
  h : ℕ → ℝ
  K : ℕ → ℝ
  rows_pos : 0 < N
  rows_le : N ≤ m
  slots : d = (N : ℝ) * k
  column : Y ≤ d * logb 2 (3 * exp 1 * k)
  count : (N : ℝ) * logb 2 ((m : ℝ) * M) ≤
    Y + logb 2 (N.factorial : ℝ) + d + d * (∑ j ∈ Finset.range J, h j)
  lower : ∀ j, 0 ≤ h j
  upper : ∀ j, h j ≤ 1
  anti : Antitone h
  cost_nonneg : ∀ j, 0 ≤ K j
  difference : ∀ j, 1 ≤ j → j ≤ J →
    K j ≤ d * (3 * (h (j-1) - h j) + (h j - h (j+1)))
  level : ∀ j, t ≤ j → j < J → Layer N j Q d (h j) (K j) (K (j+1))

variable {k m M t : ℕ} {Q : ℝ}

/-- The entire finite summation under the structural hypotheses. -/
theorem Experiment.sum_bound (E : Experiment k m M t Q)
    (hk : 0 < k) (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t) :
    ∑ j ∈ Finset.range E.J, E.h j < 750000 + 3 * t := by
  have hd : 0 < E.d := by
    rw [E.slots]
    have hn := E.rows_pos
    positivity
  exact sum_lt_of_mask_at ht hQ hd E.lower E.upper E.anti E.cost_nonneg E.difference
    (fun j hj hj' => (E.level j hj hj').step)

/-- Explicit finite count for an arbitrary fixed collision factor. -/
theorem Experiment.bound (E : Experiment k m M t Q)
    (hk : 0 < k) (ht : 1 ≤ t) (hQ : Q ≤ (2 : ℝ)^t) :
    M ≤ k.factorial * 2 ^ ((1000000 + 3 * t) * k) := by
  have hy := E.column
  have hc := E.count
  rw [E.slots] at hy hc
  exact count_of_log_at (t := t) hk E.rows_pos E.rows_le hy hc
    (by linarith only [E.sum_bound hk ht hQ])

/-- Original numerical specialization. -/
theorem Experiment.bound26 (E : Experiment k m M 26 Q)
    (hk : 0 < k) (hQ : Q ≤ (2 : ℝ)^26) :
    M ≤ k.factorial * 2 ^ (1000000 * k) := by
  have hy := E.column
  have hc := E.count
  rw [E.slots] at hy hc
  have hs := E.sum_bound hk (by decide) hQ
  norm_num at hs
  exact count_of_log hk E.rows_pos E.rows_le hy hc (by linarith only [hs])

end UniformCount.Tally
