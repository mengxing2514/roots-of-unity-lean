module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Growth of the representation counts

The combinatorial construction provides independent directions for every
large requested size, with bounded overshoot. The following argument uses
only the resulting packing inequalities and an exponential upper bound.
It applies both to ordinary counts and to counts with factorial weights.
-/

namespace Unity.Growth

open Filter Topology
noncomputable section

def root (c : ℕ → ℝ) (n : ℕ) : ℝ := c n ^ (1 / (n : ℝ))

def rate (c : ℕ → ℝ) : ℝ := sSup (root c '' Set.Ici 1)

def Upper (c : ℕ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → c n ≤ C ^ n

/-- It suffices to replicate those entries which are at least one. -/
def Packing (c : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → 1 ≤ c d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, (1 - ε) * (n : ℝ) ≤ (d : ℝ) * l ∧ c d ^ l ≤ c n

/-- At each of the m' directions put either one block of length d,
a filler of length two, or a singleton. The overshoot bound and the
threshold may depend on d. -/
def DirectionPacking (c : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ m' : ℕ, m ≤ m' ∧ m' ≤ m + C ∧
      ∀ l b : ℕ, l + b ≤ m' → c d ^ l ≤ c (m' + (d-1)*l + b)

variable {c a : ℕ → ℝ}

/-- Dividing the unused length by d-1 leaves room for every filler.
The resulting number of uncovered positions is bounded independently of n. -/
theorem split_length {n d m' C : ℕ} (hd : 2 ≤ d)
    (hn : 2 * (d + C) ≤ n) (hm : n / d + d ≤ m') (hm' : m' ≤ n / d + d + C) :
    ∃ l b : ℕ, l + b ≤ m' ∧ n = m' + (d-1)*l + b ∧ n ≤ d*l + d*(d+C+2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hdiv := Nat.mul_div_le n (2+k)
  have hnext := Nat.lt_mul_div_succ n (show 0 < 2+k by omega)
  have hmle : m' ≤ n := by
    have he : 2 * (n / (2+k)) ≤ n := by nlinarith
    omega
  let l := (n-m') / (k+1)
  let b := (n-m') % (k+1)
  have he : n = m' + (k+1)*l + b := by
    have hu : (k+1)*l + b = n-m' := Nat.div_add_mod _ _
    omega
  have hb : b < k+1 := Nat.mod_lt _ (by omega)
  have h₁ := Nat.mul_le_mul_left (2+k) hm
  have h₂ := Nat.mul_le_mul_left (2+k) hm'
  have h₃ := Nat.mul_le_mul_left (2+k) (show b ≤ k by omega)
  have hlen : l+b ≤ m' := by
    apply le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    nlinarith
  refine ⟨l,b,hlen,by rw [show 2+k-1 = k+1 by omega]; exact he,?_⟩
  have h₄ := Nat.mul_le_mul_left k (show l ≤ m' by omega)
  nlinarith

theorem packing_of_directions (h : DirectionPacking c) : Packing c := by
  intro d hd _ ε hε
  obtain ⟨C,M,hdir⟩ := h d hd
  let K := d * (d+C+2)
  obtain ⟨N,hN⟩ := exists_nat_gt ((K : ℝ) / ε)
  filter_upwards [eventually_ge_atTop (M*d),eventually_ge_atTop (2*(d+C)),
    eventually_ge_atTop N] with n hn hn' hn''
  have hdiv : M ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  obtain ⟨m',hlo,hhi,happly⟩ := hdir (n / d + d) (by omega)
  obtain ⟨l,b,hlen,he,hrem⟩ := split_length hd hn' hlo hhi
  refine ⟨l,?_,by rw [he]; exact happly l b hlen⟩
  have hle : (K : ℝ) ≤ (n : ℝ)*ε :=
    (div_le_iff₀ hε).mp (hN.le.trans (by exact_mod_cast hn''))
  have hr : (n : ℝ) ≤ (d : ℝ) * l + K := by exact_mod_cast hrem
  linarith

/-- Filling every direction by a singleton gives a nontrivial
index of weight at least one. -/
theorem DirectionPacking.anchor (h : DirectionPacking c) :
    ∃ d : ℕ, 2 ≤ d ∧ 1 ≤ c d := by
  obtain ⟨_,M,hh⟩ := h 2 le_rfl
  obtain ⟨d,hd,_,hb⟩ := hh (M+2) (by omega)
  exact ⟨d,by omega,by simpa using hb 0 0 (by omega)⟩

/-- The set of positive-index roots is bounded even if the original
sequence vanishes at some indices. -/
theorem root_bounded (hc : ∀ n, 0 ≤ c n) (hup : Upper c) :
    BddAbove (root c '' Set.Ici 1) := by
  obtain ⟨C,hC,hu⟩ := hup
  refine ⟨C,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  change 1 ≤ n at hn
  calc
    root c n ≤ (C^n) ^ (1/(n : ℝ)) := Real.rpow_le_rpow (hc n) (hu n hn) (by positivity)
    _ = C := by rw [one_div,Real.pow_rpow_inv_natCast hC (by omega)]

theorem root_le_rate (hc : ∀ n, 0 ≤ c n) (hup : Upper c) {n : ℕ} (hn : 1 ≤ n) :
    root c n ≤ rate c :=
  le_csSup (root_bounded hc hup) ⟨n,hn,rfl⟩

theorem one_le_rate (hc : ∀ n, 0 ≤ c n) (h₂ : 1 ≤ c 2) (hup : Upper c) :
    1 ≤ rate c :=
  (Real.one_le_rpow h₂ (by positivity : (0 : ℝ) ≤ 1 / ((2 : ℕ) : ℝ))).trans
    (root_le_rate hc hup (by decide : 1 ≤ (2 : ℕ)))

theorem one_le_rate_of_directions (hc : ∀ n, 0 ≤ c n) (hup : Upper c)
    (h : DirectionPacking c) : 1 ≤ rate c := by
  obtain ⟨d,hd,he⟩ := h.anchor
  have hr : 1 ≤ root c d := Real.one_le_rpow he (by positivity)
  exact hr.trans (root_le_rate hc hup (by omega))

theorem rate_mono (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 ≤ c n) (hu : Upper c)
    (hle : ∀ n, 1 ≤ n → a n ≤ c n) : rate a ≤ rate c := by
  refine csSup_le ⟨root a 1,1,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  refine le_trans ?_ (root_le_rate hc hu hn)
  exact Real.rpow_le_rpow (ha n) (hle n hn) (by positivity)

theorem coeff_le_rate_pow (hc : ∀ n, 0 ≤ c n) (hup : Upper c) {n : ℕ} (hn : 1 ≤ n) :
    c n ≤ rate c ^ n := by
  have h₀ : 0 ≤ root c n := Real.rpow_nonneg (hc n) _
  have he := pow_le_pow_left₀ h₀ (root_le_rate hc hup hn) n
  rwa [root,one_div,Real.rpow_inv_natCast_pow (hc n) (by omega)] at he

private theorem near_one {x y : ℝ} (h : y < x) :
    ∃ ε : ℝ, 0 < ε ∧ y < x ^ (1 - ε) := by
  have he : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
  have hlim : Tendsto (fun ε : ℝ => x ^ (1 - ε)) (𝓝[>] 0) (𝓝 x) := by
    simpa only [Real.rpow_one] using
      (tendsto_const_nhds (x := x)).rpow he (Or.inr zero_lt_one)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hp.and (hlim.eventually_const_lt h)).exists

/-- Replication approaches any fixed root from below, uniformly for
all sufficiently large output lengths. -/
theorem eventually_above (hc : ∀ n, 0 ≤ c n) (hpack : Packing c)
    {d : ℕ} (hd : 2 ≤ d) (hcd : 1 ≤ c d) {y : ℝ} (hy : y < root c d) :
    ∀ᶠ n : ℕ in atTop, y < root c n := by
  obtain ⟨ε,hε,hnear⟩ := near_one hy
  filter_upwards [hpack d hd hcd ε hε,eventually_ge_atTop 1] with n h hn
  obtain ⟨l,hlen,hcount⟩ := h
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine hnear.trans_le ?_
  calc
    root c d ^ (1 - ε) = c d ^ ((1 / (d : ℝ)) * (1 - ε)) :=
      (Real.rpow_mul (hc d) _ _).symm
    _ ≤ c d ^ ((l : ℝ) * (1 / (n : ℝ))) := by
      apply Real.rpow_le_rpow_of_exponent_le hcd
      field_simp
      linarith
    _ = (c d ^ l) ^ (1 / (n : ℝ)) := Real.rpow_natCast_mul (hc d) _ _
    _ ≤ root c n := Real.rpow_le_rpow (pow_nonneg (hc d) l) hcount (by positivity)

private theorem root_tendsto_aux (hc : ∀ n, 0 ≤ c n) (h₁ : c 1 ≤ 1)
    (hanchor : ∃ d : ℕ, 2 ≤ d ∧ 1 ≤ c d)
    (hup : Upper c) (hpack : Packing c) :
    Tendsto (root c) atTop (𝓝 (rate c)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    by_cases hy' : y < 1
    · obtain ⟨d,hd,he⟩ := hanchor
      exact eventually_above hc hpack hd he
        (hy'.trans_le (Real.one_le_rpow he (by positivity)))
    have hne : (root c '' Set.Ici 1).Nonempty := ⟨root c 1,1,Set.mem_Ici.mpr le_rfl,rfl⟩
    obtain ⟨_,⟨d,hd,rfl⟩,hdy⟩ := exists_lt_of_lt_csSup hne hy
    have hr : 1 < root c d := (le_of_not_gt hy').trans_lt hdy
    have hcd : 1 < c d := by
      by_contra! he
      exact hr.not_ge (Real.rpow_le_one (hc d) he (by positivity))
    have hd₂ : 2 ≤ d := by
      change 1 ≤ d at hd
      by_contra! he
      have : d = 1 := by omega
      exact h₁.not_gt (this ▸ hcd)
    exact eventually_above hc hpack hd₂ hcd.le hdy
  · intro y hy
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (root_le_rate hc hup hn).trans_lt hy

/-- The limit equals the supremum over every positive index, including
the initial indices. The hypotheses at lengths one and two allow zeros
elsewhere and do not presume strict exponential growth. -/
theorem root_tendsto (hc : ∀ n, 0 ≤ c n) (h₁ : c 1 ≤ 1) (h₂ : 1 ≤ c 2)
    (hup : Upper c) (hpack : Packing c) :
    Tendsto (root c) atTop (𝓝 (rate c)) :=
  root_tendsto_aux hc h₁ ⟨2,le_rfl,h₂⟩ hup hpack

theorem root_tendsto_of_directions (hc : ∀ n, 0 ≤ c n) (h₁ : c 1 ≤ 1)
    (hup : Upper c) (h : DirectionPacking c) :
    Tendsto (root c) atTop (𝓝 (rate c)) :=
  root_tendsto_aux hc h₁ h.anchor hup (packing_of_directions h)

/-- The shift of the exponent from 1/n to 1/(n+1) costs a factor
tending to one, as does the loss from forgetting a mark. -/
theorem shifted_tendsto {L : ℝ} (hc : ∀ n, 0 ≤ c n) (ha : ∀ n, 0 ≤ a n)
    (ht : Tendsto (root c) atTop (𝓝 L))
    (hmark : ∀ n : ℕ, 1 ≤ n → a (n+1) ≤ c n ∧ c n ≤ ((n : ℝ)+1)*a (n+1)) :
    Tendsto (root a) atTop (𝓝 L) := by
  have hr : Tendsto (fun n : ℕ => c n ^ (1 / ((n : ℝ)+1))) atTop (𝓝 L) := by
    have he := ht.rpow (tendsto_natCast_div_add_atTop (1 : ℝ)) (Or.inr zero_lt_one)
    rw [Real.rpow_one] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [root]
    rw [← Real.rpow_mul (hc n)]
    congr 1
    field_simp
  have hm : Tendsto (fun n : ℕ => ((n : ℝ)+1) ^ (1 / ((n : ℝ)+1))) atTop (𝓝 1) := by
    have ht' := tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr ht'
  have hlo := hr.div hm one_ne_zero
  rw [div_one] at hlo
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hr ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < ((n : ℝ)+1) ^ (1 / ((n : ℝ)+1)) := by positivity
    apply (div_le_iff₀ hpos).mpr
    unfold root
    rw [Nat.cast_add,Nat.cast_one,mul_comm,← Real.mul_rpow (by positivity) (ha _)]
    exact Real.rpow_le_rpow (hc n) (hmark n hn).2 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    unfold root
    rw [Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow (ha _) (hmark n hn).1 (by positivity)

/-- Arbitrarily large powers of the finite family polynomial are
paid for by a finite collection of actual positive lengths. -/
def FinitePowerDominated (c : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ ∃ s : Finset ℕ,
    (∀ n ∈ s, 1 ≤ n) ∧ F x ^ p ≤ ∑ n ∈ s, c n * x ^ n

/-- The same comparison against the full series is needed only
inside the interval of convergence. -/
def PowerDominated (c : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x * rate c < 1 → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧
    F x ^ p ≤ ∑' n : ℕ, c (n+1) * x ^ (n+1)

variable {F : ℝ → ℝ}

theorem subcritical_summable (hc : ∀ n, 0 ≤ c n) (hup : Upper c)
    {x : ℝ} (hx : 0 < x) (hsub : x * rate c < 1) :
    Summable (fun n : ℕ => c (n+1) * x ^ (n+1)) := by
  have hrate : 0 ≤ rate c :=
    (show 0 ≤ root c 1 from Real.rpow_nonneg (hc 1) _).trans (root_le_rate hc hup le_rfl)
  have hg : Summable (fun n : ℕ => (x * rate c) ^ (n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (mul_nonneg hx.le hrate) hsub)
  refine hg.of_nonneg_of_le (fun n => mul_nonneg (hc _) (pow_nonneg hx.le _)) ?_
  intro n
  rw [mul_pow,mul_comm (x ^ (n+1))]
  exact mul_le_mul_of_nonneg_right (coeff_le_rate_pow hc hup (by omega)) (pow_nonneg hx.le _)

theorem powerDominated_of_finite (hc : ∀ n, 0 ≤ c n) (hup : Upper c)
    (h : FinitePowerDominated c F) : PowerDominated c F := by
  intro x hx hsub N
  obtain ⟨p,hp,s,hs,hb⟩ := h x hx N
  have hi : Set.InjOn (fun n : ℕ => n-1) ↑s := by
    intro m hm n hn he
    have := hs m hm
    have := hs n hn
    dsimp at he
    omega
  refine ⟨p,hp,hb.trans ?_⟩
  have he := (subcritical_summable hc hup hx hsub).sum_le_tsum (s.image (fun n => n-1))
    (fun n _ => mul_nonneg (hc _) (pow_nonneg hx.le _))
  rw [Finset.sum_image hi] at he
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) he
  intro n hn
  rw [Nat.sub_add_cancel (hs n hn)]

/-- A finite family cannot have value greater than one at an
interior point, since its arbitrarily high powers stay bounded. -/
theorem subcritical_le_one (h : PowerDominated c F) {x : ℝ} (hx : 0 < x)
    (hsub : x * rate c < 1) : F x ≤ 1 := by
  by_contra! hgt
  have ht := tendsto_pow_atTop_atTop_of_one_lt hgt
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ht.eventually (eventually_gt_atTop (∑' n : ℕ, c (n+1) * x ^ (n+1))))
  obtain ⟨p,hp,hle⟩ := h x hx hsub N
  exact (hN p hp).not_ge hle

/-- Pass to the boundary for a fixed continuous family. Convergence
of the full series at the endpoint is not an input. -/
theorem boundary_le_one (hf : Continuous F) (h : PowerDominated c F)
    {x : ℝ} (hx : 0 < x) (he : x * rate c ≤ 1) : F x ≤ 1 := by
  have ht : Tendsto F (𝓝[<] x) (𝓝 (F x)) := hf.continuousWithinAt
  apply le_of_tendsto ht
  have hp : ∀ᶠ y : ℝ in 𝓝[<] x, 0 < y :=
    (eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ y : ℝ in 𝓝[<] x, y < x := self_mem_nhdsWithin
  filter_upwards [hp,hl] with y hy hyx
  apply subcritical_le_one h hy
  by_cases hr : 0 < rate c
  · exact (mul_lt_mul_of_pos_right hyx hr).trans_le he
  · exact (mul_nonpos_of_nonneg_of_nonpos hy.le (le_of_not_gt hr)).trans_lt zero_lt_one

theorem strict_rate_of_value (hf : Continuous F) (h : PowerDominated c F)
    {x : ℝ} (hx : 0 < x) (hval : 1 < F x) : 1 / x < rate c := by
  apply (div_lt_iff₀ hx).mpr
  rw [mul_comm]
  exact lt_of_not_ge fun he => hval.not_ge (boundary_le_one hf h hx he)

theorem strict_rate (hf : Continuous F) (h : PowerDominated c F)
    (hval : 1 < F (20/59)) : 59/20 < rate c := by
  have hh := strict_rate_of_value hf h (by norm_num : (0 : ℝ) < 20/59) hval
  norm_num at hh ⊢
  exact hh

/-- Finite subfamilies with unrestricted replication already force a
strict lower bound from one numerical evaluation. -/
theorem strict_rate_of_finite (hc : ∀ n, 0 ≤ c n) (hup : Upper c)
    (hf : Continuous F) (h : FinitePowerDominated c F) (hval : 1 < F (20/59)) :
    59/20 < rate c :=
  strict_rate hf (powerDominated_of_finite hc hup h) hval

/-- Finite truncations of the representation series suffice for the
critical mass bound. Both summability and the bound are conclusions. -/
theorem critical_mass_of_pos (hc : ∀ n, 0 ≤ c n) (hr : 0 < rate c)
    (h : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      PowerDominated c (fun x => ∑ n ∈ s, c n * x ^ n)) :
    Summable (fun n : ℕ => c (n+1) * (rate c)⁻¹ ^ (n+1)) ∧
    (∑' n : ℕ, c (n+1) * (rate c)⁻¹ ^ (n+1)) ≤ 1 := by
  have hu (s : Finset ℕ) : (∑ n ∈ s, c (n+1) * (rate c)⁻¹ ^ (n+1)) ≤ 1 := by
    let t := s.image (fun i => i+1)
    have ht : ∀ i ∈ t, 1 ≤ i := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      omega
    have hcont : Continuous (fun x : ℝ => ∑ n ∈ t, c n * x ^ n) :=
      continuous_finsetSum t fun n _ => continuous_const.mul (continuous_pow n)
    have hh := boundary_le_one hcont (h t ht) (inv_pos.mpr hr) (inv_mul_cancel₀ hr.ne').le
    have hi : Set.InjOn (fun i : ℕ => i+1) ↑s := by intro i _ j _ he; exact Nat.add_right_cancel he
    rwa [show t = s.image (fun i => i+1) from rfl,Finset.sum_image hi] at hh
  have hs : Summable (fun n : ℕ => c (n+1) * (rate c)⁻¹ ^ (n+1)) :=
    summable_of_sum_le (fun n => mul_nonneg (hc _) (pow_nonneg (inv_pos.mpr hr).le _)) hu
  exact ⟨hs,hs.tsum_le_of_sum_le hu⟩

theorem critical_mass (hc : ∀ n, 0 ≤ c n) (h₂ : 1 ≤ c 2) (hup : Upper c)
    (h : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      PowerDominated c (fun x => ∑ n ∈ s, c n * x ^ n)) :
    Summable (fun n : ℕ => c (n+1) * (rate c)⁻¹ ^ (n+1)) ∧
    (∑' n : ℕ, c (n+1) * (rate c)⁻¹ ^ (n+1)) ≤ 1 :=
  critical_mass_of_pos hc (zero_lt_one.trans_le (one_le_rate hc h₂ hup)) h

theorem critical_mass_of_finite (hc : ∀ n, 0 ≤ c n) (h₂ : 1 ≤ c 2) (hup : Upper c)
    (h : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      FinitePowerDominated c (fun x => ∑ n ∈ s, c n * x ^ n)) :
    Summable (fun n : ℕ => c (n+1) * (rate c)⁻¹ ^ (n+1)) ∧
    (∑' n : ℕ, c (n+1) * (rate c)⁻¹ ^ (n+1)) ≤ 1 :=
  critical_mass hc h₂ hup fun s hpos => powerDominated_of_finite hc hup (h s hpos)

theorem critical_mass_of_directions (hc : ∀ n, 0 ≤ c n) (hup : Upper c)
    (hdir : DirectionPacking c)
    (h : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      FinitePowerDominated c (fun x => ∑ n ∈ s, c n * x ^ n)) :
    Summable (fun n : ℕ => c (n+1) * (rate c)⁻¹ ^ (n+1)) ∧
    (∑' n : ℕ, c (n+1) * (rate c)⁻¹ ^ (n+1)) ≤ 1 :=
  critical_mass_of_pos hc (zero_lt_one.trans_le (one_le_rate_of_directions hc hup hdir))
    fun s hpos => powerDominated_of_finite hc hup (h s hpos)

/-- A numerical certificate may be evaluated strictly to the left of
20/59. No monotonicity assumption on the polynomial is necessary. -/
theorem strict_rate_of_certificate (hc : ∀ n, 0 ≤ c n) (hup : Upper c)
    (hf : Continuous F) (h : FinitePowerDominated c F) {x : ℝ}
    (hx : 0 < x) (hsmall : x ≤ 20/59) (hval : 1 < F x) : 59/20 < rate c := by
  refine lt_of_le_of_lt ?_ (strict_rate_of_value hf (powerDominated_of_finite hc hup h) hx hval)
  rw [le_div_iff₀ hx]
  linarith

/-- Strictness at the limit gives a lower bound for every large length. -/
theorem eventually_ge_pow (hc : ∀ n, 0 ≤ c n) {L b : ℝ}
    (ht : Tendsto (root c) atTop (𝓝 L)) (hb : 0 ≤ b) (hlt : b < L) :
    ∀ᶠ n : ℕ in atTop, b ^ n ≤ c n := by
  filter_upwards [ht.eventually_const_lt hlt,eventually_gt_atTop (0 : ℕ)] with n hn hp
  have he := pow_le_pow_left₀ hb hn.le n
  rwa [root,one_div,Real.rpow_inv_natCast_pow (hc n) hp.ne'] at he

/-- The ordered count at length k divided by (k-1)!. -/
def normalized (a : ℕ → ℝ) (k : ℕ) : ℝ := a k / ((k-1).factorial : ℝ)

theorem ordered_tendsto {L : ℝ} (hc : ∀ n, 0 ≤ c n) (ha : ∀ n, 0 ≤ a n)
    (ht : Tendsto (root c) atTop (𝓝 L))
    (hord : ∀ n : ℕ, 1 ≤ n → a (n+1) = (n.factorial : ℝ) * c n) :
    Tendsto (root (normalized a)) atTop (𝓝 L) := by
  refine shifted_tendsto hc (fun k => div_nonneg (ha _) (Nat.cast_nonneg _)) ht ?_
  intro n hn
  have hp : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [normalized,hord n hn,Nat.add_sub_cancel,mul_div_cancel_left₀ _ hp]
  exact ⟨le_rfl,by nlinarith [hc n, Nat.cast_nonneg (α := ℝ) n]⟩

theorem eventually_ordered_ge_pow (ha : ∀ n, 0 ≤ a n) {L b : ℝ}
    (ht : Tendsto (root (normalized a)) atTop (𝓝 L)) (hb : 0 ≤ b) (hlt : b < L) :
    ∀ᶠ k : ℕ in atTop, ((k-1).factorial : ℝ) * b ^ k ≤ a k := by
  have hn (k : ℕ) : 0 ≤ normalized a k := div_nonneg (ha _) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_pow hn ht hb hlt] with k hk
  unfold normalized at hk
  rw [mul_comm]
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (k-1) :
    0 < ((k-1).factorial : ℝ))).mp hk

/-- Express the limit in the form c(n) = L^(n+o(n)), with an explicit
real error sequence and its limiting ratio. -/
theorem asymptotic_power (hc : ∀ n, 0 ≤ c n) {L : ℝ} (hL : 1 < L)
    (ht : Tendsto (root c) atTop (𝓝 L)) :
    ∃ e : ℕ → ℝ, Tendsto (fun n => e n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, c n = L ^ ((n : ℝ) + e n) := by
  have hpos := zero_lt_one.trans hL
  have hlog := (Real.log_pos hL).ne'
  let u := fun n => Real.log (root c n) / Real.log L - 1
  have hu : Tendsto u atTop (𝓝 0) := by
    have he := ((Real.continuousAt_log hpos.ne').tendsto.comp ht).div
      (tendsto_const_nhds (x := Real.log L)) hlog
    rw [div_self hlog] at he
    simpa only [u,Pi.div_apply,Function.comp_apply,sub_self] using
      he.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨fun n => (n : ℝ) * u n,hu.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).symm
  · filter_upwards [ht.eventually_const_lt hpos,eventually_gt_atTop (0 : ℕ)] with n hx hn
    have he : Real.log L * ((n : ℝ) + (n : ℝ) * u n) =
        (n : ℝ) * Real.log (root c n) := by
      unfold u
      field_simp
      ring
    rw [Real.rpow_def_of_pos hpos,he,Real.exp_nat_mul,Real.exp_log hx,root,one_div,
      Real.rpow_inv_natCast_pow (hc n) hn.ne']

end
end Unity.Growth
