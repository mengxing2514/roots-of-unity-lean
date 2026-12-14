module

public import UnityRelations.ColourMertens
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators Topology
open Finset Filter Real

set_option maxHeartbeats 300000

namespace Unity.PrimeDivisor

noncomputable section

def ratioInv (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)

def gap (S : Finset ℕ) : ℝ := 2 * ratioInv S - 1

def threshold (S : Finset ℕ) : ℝ := 2 + 2 / gap S

def before (S : Finset ℕ) (p : ℕ) : Finset ℕ := S.filter (· < p)

def legal (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ 0 < gap (before S p) ∧ threshold (before S p) ≤ p

def tail (X N : ℕ) : Finset ℕ := (Boundary.primesTo N).filter (X ≤ ·)

theorem mem_tail {X N p : ℕ} : p ∈ tail X N ↔ p ≤ N ∧ p.Prime ∧ X ≤ p := by
  simp [tail, Boundary.mem_primesTo, and_assoc]

theorem ratioInv_le_one {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) : ratioInv S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [ratioInv]
  | @insert p S hn ih =>
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hp p (mem_insert_self _ _)).one_lt.le
    have h : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
    have hl : 1 - (p : ℝ)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr ((show 0 ≤ (p : ℝ) from Nat.cast_nonneg p))]
    have hi := ih (fun q hq => hp q (mem_insert_of_mem hq))
    rw [ratioInv, prod_insert hn]
    change (1 - (p : ℝ)⁻¹) * ratioInv S ≤ 1
    calc
      _ ≤ (1 - (p : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hi h
      _ ≤ _ := by simpa only [mul_one] using hl

theorem gap_le_one {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) : gap S ≤ 1 := by
  unfold gap
  linarith [ratioInv_le_one hp]

theorem gap_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    gap (insert p S) = gap S - (1 + gap S) / (p : ℝ) := by
  unfold gap ratioInv
  rw [prod_insert hp, div_eq_mul_inv]
  ring

theorem legal_insert {S : Finset ℕ} (hS : legal S) {p : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hprev : ∀ q ∈ S, q < p)
    (hd : 0 < gap S) (ht : threshold S ≤ p) :
    legal (insert p S) := by
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · have he : before (insert q S) q = S := by
      ext r
      simp only [before, mem_filter, mem_insert]
      constructor
      · rintro ⟨hr,hl⟩
        exact hr.resolve_left (by omega)
      · exact fun hr => ⟨Or.inr hr,hprev r hr⟩
    simpa only [he] using And.intro hp ⟨h5,hd,ht⟩
  · have he : before (insert p S) q = before S q := by
      ext r
      simp only [before, mem_filter, mem_insert]
      constructor
      · rintro ⟨hr,hl⟩
        exact ⟨hr.resolve_left (by have := hprev q hq; omega),hl⟩
      · rintro ⟨hr,hl⟩
        exact ⟨Or.inr hr,hl⟩
    simpa only [he] using hS q hq

theorem ratioInv_eq_inv (S : Finset ℕ) : ratioInv S = (Boundary.euler S)⁻¹ := by
  unfold ratioInv Boundary.euler
  rw [← prod_inv_distrib]
  simp

theorem euler_pos_of_primes {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    0 < Boundary.euler S :=
  zero_lt_one.trans_le (Boundary.one_le_euler hp)

theorem tail_succ_prime {X n : ℕ} (hn : n.succ.Prime) (hX : X ≤ n.succ) :
    tail X n.succ = insert n.succ (tail X n) := by
  ext p
  simp only [mem_tail, mem_insert]
  constructor
  · rintro ⟨hl,hr,h⟩
    by_cases he : p = n.succ
    · exact Or.inl he
    · exact Or.inr ⟨by omega,hr,h⟩
  · rintro (rfl | ⟨hl,hr,h⟩)
    · exact ⟨le_rfl,hn,hX⟩
    · exact ⟨by omega,hr,h⟩

theorem tail_succ_other {X n : ℕ} (h : ¬ (n.succ.Prime ∧ X ≤ n.succ)) :
    tail X n.succ = tail X n := by
  ext p
  simp only [mem_tail]
  constructor
  · rintro ⟨hl,hp,hX⟩
    refine ⟨?_,hp,hX⟩
    by_contra hl'
    have he : p = n.succ := by omega
    exact h ⟨he ▸ hp,he ▸ hX⟩
  · rintro ⟨hl,hp,hX⟩
    exact ⟨by omega,hp,hX⟩

theorem gap_step_iff {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (hp0 : 0 < p)
    (hd : 0 < gap S) : gap S / 2 ≤ gap (insert p S) ↔ threshold S ≤ (p : ℝ) := by
  have hp0' : 0 < (p : ℝ) := by exact_mod_cast hp0
  rw [gap_insert hp, threshold]
  constructor
  · intro h
    have h₁ : (1 + gap S) / (p : ℝ) ≤ gap S / 2 := by linarith
    have h₂ := (div_le_iff₀ hp0').mp h₁
    have h₃ : 2 / gap S ≤ (p : ℝ) - 2 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith
  · intro h
    have h₁ : 2 / gap S ≤ (p : ℝ) - 2 := by linarith
    have h₂ := (div_le_iff₀ hd).mp h₁
    have h₃ : (1 + gap S) / (p : ℝ) ≤ gap S / 2 := by
      apply (div_le_iff₀ hp0').mpr
      nlinarith
    linarith

theorem prefix_euler_unbounded (z : ℝ) (N : ℕ) :
    ∃ n ≥ N, z < Boundary.euler (Boundary.primesTo n) := by
  obtain ⟨C,_,hC⟩ := ColourMertens.euler_prefix_bound
  have hlim : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim' := hlim.const_mul_atTop (exp_pos eulerMascheroniConstant)
  have he := hlim'.eventually_gt_atTop (z+C)
  obtain ⟨n,hn,hN,h2⟩ := (he.and ((eventually_ge_atTop N).and (eventually_ge_atTop 2))).exists
  refine ⟨n,hN,?_⟩
  have h := (abs_le.mp (hC n h2)).1
  linarith

theorem tail_euler_bound (X n : ℕ) :
    Boundary.euler (Boundary.primesTo n) ≤
      Boundary.euler (Boundary.primesTo X) * Boundary.euler (tail X n) := by
  have hsub : tail X n ⊆ Boundary.primesTo n := by
    intro p hp
    obtain ⟨h,hh,_⟩ := mem_tail.mp hp
    exact Boundary.mem_primesTo.mpr ⟨h,hh⟩
  have hrest : Boundary.primesTo n \ tail X n ⊆ Boundary.primesTo X := by
    intro p hp
    obtain ⟨hp,hpt⟩ := mem_sdiff.mp hp
    obtain ⟨hn,hp⟩ := Boundary.mem_primesTo.mp hp
    exact Boundary.mem_primesTo.mpr ⟨by
      by_contra hh
      exact hpt (mem_tail.mpr ⟨hn,hp,by omega⟩),hp⟩
  calc
    _ = Boundary.euler (Boundary.primesTo n \ tail X n) * Boundary.euler (tail X n) := by
      unfold Boundary.euler
      exact (prod_sdiff hsub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Boundary.euler_mono (fun p h => (Boundary.mem_primesTo.mp h).2) hrest)
      (euler_pos_of_primes (fun p h => (mem_tail.mp h).2.1)).le

theorem exists_bad_step (X : ℕ) (hX : 5 ≤ X) :
    ∃ n, gap (tail X n.succ) < gap (tail X n) / 2 := by
  by_contra h
  push Not at h
  have hpos : ∀ n : ℕ, 0 < gap (tail X n) := by
    intro n
    induction n with
    | zero =>
      have he : tail X 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        have := mem_tail.mp hq
        omega
      simp [he, gap, ratioInv]
    | succ n ih => exact (half_pos ih).trans_le (h n)
  let c := Boundary.euler (Boundary.primesTo X)
  have hc : 0 < c := euler_pos_of_primes (fun p h => (Boundary.mem_primesTo.mp h).2)
  obtain ⟨n,_,hk⟩ := prefix_euler_unbounded (2*c) 0
  have he : Boundary.euler (tail X n) < 2 := by
    have hg := hpos n
    have ht : 0 < Boundary.euler (tail X n) :=
      euler_pos_of_primes (fun p h => (mem_tail.mp h).2.1)
    rw [gap, ratioInv_eq_inv] at hg
    have hi : (1 : ℝ) / 2 < (Boundary.euler (tail X n))⁻¹ := by linarith
    have hi' : (2:ℝ)⁻¹ < (Boundary.euler (tail X n))⁻¹ := by simpa only [one_div] using hi
    exact (inv_lt_inv₀ (by positivity : (0 : ℝ) < 2) ht).mp hi'
  have hmul := mul_lt_mul_of_pos_left he hc
  have hlt : Boundary.euler (Boundary.primesTo n) < c * 2 :=
    (tail_euler_bound X n).trans_lt hmul
  linarith

theorem fixed_seed (X : ℕ) (hX : 5 ≤ X) :
    ∃ S : Finset ℕ, legal S ∧ 0 < gap S ∧ gap S ≤ 1 ∧
      (X : ℝ) < threshold S ∧ (∀ p ∈ S, (p : ℝ) < threshold S) := by
  let hex := exists_bad_step X hX
  let k := Nat.find hex
  have hk : gap (tail X k.succ) < gap (tail X k) / 2 := Nat.find_spec hex
  have hpre : ∀ n ≤ k, legal (tail X n) ∧ 0 < gap (tail X n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have he : tail X 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        have := mem_tail.mp hq
        omega
      simp [he, legal, gap, ratioInv]
    | succ n ih =>
      intro hnk
      obtain ⟨hl,hg⟩ := ih (by omega)
      by_cases hp : n.succ.Prime ∧ X ≤ n.succ
      · have hne : n.succ ∉ tail X n := by
          simp [mem_tail]
        have hstep : gap (tail X n) / 2 ≤ gap (tail X n.succ) := by
          exact le_of_not_gt (Nat.find_min hex (show n < k by omega))
        have hEq := tail_succ_prime hp.1 hp.2
        have hth := (gap_step_iff hne (Nat.succ_pos _) hg).mp (hEq ▸ hstep)
        refine ⟨?_,(half_pos hg).trans_le hstep⟩
        rw [hEq]
        exact legal_insert hl hp.1 (hX.trans hp.2)
          (fun q hq => Nat.lt_succ_of_le (mem_tail.mp hq).1) hg hth
      · rw [tail_succ_other hp]
        exact ⟨hl,hg⟩
  obtain ⟨hleg,hpos⟩ := hpre k le_rfl
  have hp : k.succ.Prime ∧ X ≤ k.succ := by
    by_contra hp
    rw [tail_succ_other hp] at hk
    linarith
  have hneq : k.succ ∉ tail X k := by simp [mem_tail]
  have hbound : (k.succ : ℝ) < threshold (tail X k) := by
    apply lt_of_not_ge
    intro h
    have hstep := (gap_step_iff hneq (Nat.succ_pos _) hpos).mpr h
    rw [tail_succ_prime hp.1 hp.2] at hk
    exact (not_lt_of_ge hstep) hk
  refine ⟨tail X k,hleg,hpos,gap_le_one (fun q h => (mem_tail.mp h).2.1),?_,?_⟩
  · exact (show (X : ℝ) ≤ (k.succ : ℝ) by exact_mod_cast hp.2).trans_lt hbound
  · intro q hq
    exact (show (q : ℝ) ≤ (k.succ : ℝ) by
      exact_mod_cast (mem_tail.mp hq).1.trans (Nat.le_succ k)).trans_lt hbound

theorem step_near {S : Finset ℕ} {p : ℕ}
    (hS : legal S) (hd : 0 < gap S) (hd1 : gap S ≤ 1)
    (hp : p.Prime) (h5 : 5 ≤ p) (hlo : threshold S < (p : ℝ))
    (hhi : (p : ℝ) ≤ (11 / 10 : ℝ) * threshold S)
    (hprev : ∀ j ∈ S, (j : ℝ) < threshold S) :
    legal (insert p S) ∧ 0 < gap (insert p S) ∧
      gap (insert p S) ≤ (3 / 5 : ℝ) * gap S ∧
      (11 / 10 : ℝ) * threshold S < threshold (insert p S) := by
  have hne : p ∉ S := fun hh => (not_lt_of_ge hlo.le) (hprev p hh)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlow := (gap_step_iff hne hp.pos hd).mpr hlo.le
  have hd' := (half_pos hd).trans_le hlow
  have hbound : gap (insert p S) ≤ (3 / 5 : ℝ) * gap S := by
    have hh : (p : ℝ) * gap S ≤ (11 / 5 : ℝ) * (1 + gap S) := by
      have hh := mul_le_mul_of_nonneg_right hhi hd.le
      unfold threshold at hh
      field_simp [hd.ne'] at hh
      nlinarith
    have hi : (2 / 5 : ℝ) * gap S ≤ (1 + gap S) / (p : ℝ) := by
      apply (le_div_iff₀ hp0).mpr
      nlinarith
    rw [gap_insert hne]
    linarith
  have hg : (10 / 3 : ℝ) / gap S ≤ 2 / gap (insert p S) := by
    apply (div_le_div_iff₀ hd hd').mpr
    linarith
  have hcomp : (11 / 10 : ℝ) * threshold S < threshold (insert p S) := by
    unfold threshold
    have hex : (11 / 10 : ℝ) * (2 + 2 / gap S) < 2 + (10 / 3 : ℝ) / gap S := by
      field_simp [hd.ne']
      nlinarith
    exact hex.trans_le (add_le_add_right hg 2)
  exact ⟨legal_insert hS hp h5 (fun j hj => by exact_mod_cast (hprev j hj).trans hlo)
    hd hlo.le, hd', hbound, hcomp⟩

theorem cutoff_parameters :
    ∃ C K : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ S : Finset ℕ, legal S ∧ 0 < gap S ∧ gap S ≤ δ ∧
        (S.card : ℝ) ≤ K + 2 * log (1 / δ) + 1 ∧
        (∀ p ∈ S, (p : ℝ) ≤ C + 3 / δ) := by
  have hpnt := eventually_atTop.1
    (Nat.eventually_exists_prime_mem_Ioc (by norm_num : (0:ℝ) < 1/10))
  obtain ⟨P,hP⟩ := hpnt
  let X := max 5 ⌈P⌉₊
  have hX : 5 ≤ X := le_max_left _ _
  have hPX : P ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 5 ⌈P⌉₊))
  obtain ⟨S,hS,hd,hd1,hT,hprev⟩ := fixed_seed X hX
  let C := 5 + S.max' (by
    by_contra h
    have hh : S = ∅ := not_nonempty_iff_eq_empty.mp h
    have : threshold S = 4 := by norm_num [hh, threshold, gap, ratioInv]
    rw [this] at hT
    have h5 : (5 : ℝ) ≤ X := by exact_mod_cast hX
    linarith)
  refine ⟨C,S.card,?_⟩
  intro δ hδ hδ1
  let r : ℕ := ⌈2 * log (1 / δ)⌉₊
  have hinv : 1 < 1 / δ := (one_lt_div hδ).mpr hδ1
  have hlog := log_pos hinv
  have hr : (r : ℝ) ≤ 2 * log (1 / δ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hbase : ∀ p ∈ S, (p : ℝ) ≤ C + 3 / δ := by
    intro p hp
    have hle : (p : ℝ) ≤ C := by exact_mod_cast (le_max' S p hp).trans (Nat.le_add_left _ _)
    linarith [show (0 : ℝ) ≤ 3 / δ by positivity]
  have hdecay : (3 / 5 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by
    have he : exp (1 : ℝ) < (25 / 9 : ℝ) := by
      linarith [exp_one_lt_d9]
    have hl := (log_lt_log (by positivity) he)
    rw [log_exp, show (25/9:ℝ) = (5/3)^2 by norm_num, log_pow] at hl
    have hh : log (3/5:ℝ) = -log (5/3:ℝ) := by
      rw [← log_inv]
      congr 1
      norm_num
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [hh, log_exp]
    linarith
  have hend : (3 / 5 : ℝ)^r ≤ δ := by
    calc
      _ ≤ (exp (-(1 / 2 : ℝ)))^r := pow_le_pow_left₀ (by norm_num) hdecay _
      _ = exp (-(1 / 2 : ℝ) * r) := by rw [← exp_nat_mul, mul_comm]
      _ ≤ exp (-log (1 / δ)) := by
        apply exp_le_exp.mpr
        have : 2 * log (1 / δ) ≤ (r : ℝ) := Nat.le_ceil _
        linarith
      _ = δ := by rw [exp_neg, exp_log (by positivity), one_div, inv_inv]
  have march : ∀ j : ℕ, ∃ T,
      legal T ∧ 0 < gap T ∧ gap T ≤ 1 ∧
      (X : ℝ) < threshold T ∧ (∀ p ∈ T, (p : ℝ) < threshold T) ∧
      T.card ≤ S.card + j ∧ (∀ p ∈ T, (p : ℝ) ≤ C + 3 / δ) ∧
      (gap T ≤ δ ∨ gap T ≤ (3 / 5 : ℝ)^j) := by
    intro j
    induction j with
    | zero =>
      exact ⟨S,hS,hd,hd1,hT,hprev,by simp,hbase,Or.inr (by simpa using hd1)⟩
    | succ j ih =>
      obtain ⟨T,hTL,ht0,ht1,htX,htprev,htCard,htBound,htGap⟩ := ih
      by_cases hstop : gap T ≤ δ
      · exact ⟨T,hTL,ht0,ht1,htX,htprev,by omega,htBound,Or.inl hstop⟩
      · obtain ⟨p,hp,hpm⟩ := hP (threshold T) (hPX.trans htX.le)
        have h5 : 5 ≤ p := by
          have h5' : (5 : ℝ) ≤ X := by exact_mod_cast hX
          exact_mod_cast (((h5'.trans htX.le).trans hpm.1.le) : (5:ℝ) ≤ p)
        have hhi : (p : ℝ) ≤ (11 / 10 : ℝ) * threshold T := by convert hpm.2 using 1; ring
        obtain ⟨hl,hg,hg3,hn⟩ := step_near hTL ht0 ht1 hp h5 hpm.1 hhi htprev
        have hne : p ∉ T := fun hm => (not_lt_of_ge hpm.1.le) (htprev p hm)
        have hTmon : threshold T ≤ threshold (insert p T) := hpm.1.le.trans (hhi.trans hn.le)
        refine ⟨insert p T,hl,hg,by linarith,htX.trans_le hTmon,?_,?_,?_,Or.inr ?_⟩
        · intro p₀ hp₀
          rcases mem_insert.mp hp₀ with rfl | hm
          · exact hhi.trans_lt hn
          · exact (htprev _ hm).trans_le hTmon
        · rw [card_insert_of_notMem hne]
          omega
        · intro p₀ hp₀
          rcases mem_insert.mp hp₀ with rfl | hm
          · have hfrac : 2 / gap T ≤ 2 / δ :=
              div_le_div_of_nonneg_left (by norm_num) hδ (lt_of_not_ge hstop).le
            have hC : (5 : ℝ) ≤ C := by unfold C; exact_mod_cast Nat.le_add_right 5 _
            calc
              _ ≤ (11 / 10 : ℝ) * (2+2/gap T) := hhi
              _ ≤ (11 / 10 : ℝ) * (2+2/δ) :=
                mul_le_mul_of_nonneg_left (by linarith [hfrac] : (2 : ℝ) + 2 / gap T ≤ 2 + 2 / δ) (by norm_num)
              _ ≤ 5 + 3 / δ := by
                apply le_of_mul_le_mul_right _ hδ
                field_simp [hδ.ne']
                linarith
              _ ≤ _ := by linarith
          · exact htBound _ hm
        · rw [pow_succ]
          calc
            _ ≤ (3 / 5 : ℝ) * gap T := hg3
            _ ≤ (3 / 5 : ℝ) * (3/5:ℝ)^j :=
              mul_le_mul_of_nonneg_left (htGap.resolve_left hstop) (by norm_num)
            _ = _ := by ring
  obtain ⟨T,hlegal,hg,_,_,_,hcard,hbig,hgap⟩ := march r
  have hc' : (T.card : ℝ) ≤ S.card + r := by exact_mod_cast hcard
  exact ⟨T,hlegal,hg,hgap.elim id (fun h => h.trans hend),by linarith,hbig⟩

/-- The survival requirement for a rectangular interval of length at
most half the prime axis follows exactly from the legal threshold. -/
theorem survival_bound {S : Finset ℕ} (hS : legal S) {p a : ℕ}
    (hp : p ∈ S) (ha : 2 * a ≤ p) :
    (1 / 2 : ℝ) ≤ (1 - (1 / ((p : ℝ) - a))) * ratioInv (before S p) := by
  obtain ⟨hp',h5,hd,hth⟩ := hS p hp
  have ha' : 2*(a:ℝ) ≤ p := by exact_mod_cast ha
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hpa : 0 < (p:ℝ)-(a:ℝ) := by linarith
  unfold threshold at hth
  have h₁ : 2 / gap (before S p) ≤ (p:ℝ)-2 := by linarith
  have h₂ := (div_le_iff₀ hd).mp h₁
  have h₃ : 1 ≤ gap (before S p) * ((p:ℝ)-(a:ℝ)-1) := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ (p:ℝ)-2*(a:ℝ) by linarith)]
  have hr : ratioInv (before S p) = (1+gap (before S p))/2 := by unfold gap; ring
  rw [hr]
  apply le_of_mul_le_mul_right _ hpa
  field_simp [hpa.ne']
  nlinarith

/-- Each reserved axis uses two disjoint intervals of this length. -/
def intervalSize (p : ℕ) : ℕ := max 2 (p / 8)

theorem interval_bounds (p : ℕ) (hp : 5 ≤ p) :
    2 * intervalSize p ≤ p ∧ p ≤ 24 * (intervalSize p - 1) := by
  unfold intervalSize
  by_cases h : p / 8 ≤ 2
  · rw [max_eq_left h]
    omega
  · rw [max_eq_right (by omega)]
    omega

def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def labels (S : Finset ℕ) : ℕ :=
  ⌈(24 : ℝ) ^ S.card * log (4 * (modulus S : ℝ))⌉₊

/-- The paper's asymptotic parameter package. In particular this does not
increase the two logarithmic powers used by the rough-support bound. -/
theorem colouring_parameters :
    ∃ C : ℕ, ∀ᶠ H : ℕ in atTop, ∃ S : Finset ℕ,
      legal S ∧ 0 < gap S ∧ gap S ≤ 1 / log (H : ℝ) ∧
      (S.card : ℝ) ≤ 3 * log (log (H : ℝ)) ∧
      (∀ p ∈ S, (p : ℝ) ≤ C * log (H : ℝ)) ∧
      (2 : ℝ) ^ S.card ≤ (log (H : ℝ)) ^ 3 ∧
      2 ≤ labels S ∧ (labels S : ℝ) ≤ (log (H : ℝ)) ^ 12 := by
  obtain ⟨C,K,hcut⟩ := cutoff_parameters
  refine ⟨C+3,?_⟩
  have hlogH : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogH : Tendsto (fun H : ℕ => log (log (H : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlogH
  filter_upwards [hlogH.eventually_ge_atTop 50, hlogH.eventually_ge_atTop ((C : ℝ)+4),
    hloglogH.eventually_ge_atTop (2*((K : ℝ)+1))] with H h50 hLC hLK
  let L := log (H : ℝ)
  have hL : 50 ≤ L := h50
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hδ : 0 < 1 / L := by positivity
  have hδ1 : 1 / L < 1 := (div_lt_one hL0).mpr hL1
  obtain ⟨S,hS,hgap0,hgap,hk,hprime⟩ := hcut (1 / L) hδ hδ1
  rw [one_div_one_div] at hk
  rw [show (3 : ℝ) / (1 / L) = 3 * L by field_simp] at hprime
  have hk25 : (S.card : ℝ) ≤ (5/2:ℝ) * log L := by
    have h : 2*((K:ℝ)+1) ≤ log L := hLK
    linarith
  have hLL : 0 ≤ log L := log_nonneg hL1.le
  have hpmax (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ (C+3:ℝ)*L := by
    have hCL : (C : ℝ) ≤ C * L := by nlinarith [mul_nonneg (Nat.cast_nonneg C : (0:ℝ) ≤ C) (show 0 ≤ L-1 by linarith)]
    linarith [hprime p hp]
  have hpsq (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ L^2 := by
    have hLC' : (C : ℝ)+4 ≤ L := hLC
    nlinarith [hprime p hp, sq_nonneg (L-2)]
  have hlog2 : log (2 : ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hlog24 : log (24 : ℝ) ≤ 4 := by
    have he : (5 / 2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have hh : (24 : ℝ) ≤ exp 4 := by
      calc
        _ ≤ (5/2:ℝ)^4 := by norm_num
        _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) he _
        _ = _ := by rw [← exp_nat_mul]; norm_num
    exact (by simpa only [log_exp] using log_le_log (by norm_num : (0:ℝ) < 24) hh)
  have hpow2 : (2 : ℝ)^S.card ≤ L^3 := by
    rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_log hL0, ← exp_nat_mul, ← exp_nat_mul]
    apply exp_le_exp.mpr
    calc
      _ ≤ (S.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ _ := by push_cast; nlinarith
  have hpow24 : (24 : ℝ)^S.card ≤ L^10 := by
    rw [← exp_log (by norm_num : (0:ℝ) < 24), ← exp_log hL0, ← exp_nat_mul, ← exp_nat_mul]
    apply exp_le_exp.mpr
    calc
      _ ≤ (S.card : ℝ) * 4 := mul_le_mul_of_nonneg_left hlog24 (by positivity)
      _ ≤ _ := by push_cast; nlinarith
  have hm : 0 < modulus S := by
    unfold modulus
    exact prod_pos fun p hp => (hS p hp).1.pos
  have hm' : 0 < (modulus S : ℝ) := by exact_mod_cast hm
  have hmpow : (modulus S : ℝ) ≤ (L^2)^S.card := by
    rw [modulus, Nat.cast_prod, ← prod_const]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) hpsq
  have hlogM : log (modulus S : ℝ) ≤ 5*(log L)^2 := by
    have hh := log_le_log hm' hmpow
    rw [log_pow, log_pow] at hh
    push_cast at hh
    nlinarith [mul_le_mul_of_nonneg_right hk25 hLL]
  have hlog4 : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith
  have hsqrt : (log L)^2 ≤ 4*L := by
    have hsq := sq_sqrt hL0.le
    have hs₀ : 0 ≤ √L := sqrt_nonneg _
    have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hL0)
    rw [log_sqrt hL0.le] at hh
    have hsq' : (log L)^2 ≤ (2*√L)^2 :=
      pow_le_pow_left₀ hLL (by linarith) _
    nlinarith
  have hm1 : (1 : ℝ) ≤ (modulus S : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hm)
  have hlogpos : 1 < log (4*(modulus S : ℝ)) := by
    have h1 : exp 1 < 4*(modulus S : ℝ) := by linarith [exp_one_lt_d9]
    simpa only [log_exp] using log_lt_log (exp_pos (1:ℝ)) h1
  have hs : log (4*(modulus S : ℝ)) ≤ L^2/2 := by
    rw [log_mul (by norm_num) hm'.ne']
    nlinarith [mul_nonneg (show 0 ≤ L-50 by linarith) (show 0 ≤ L by linarith)]
  have hrc : (labels S : ℝ) ≤ L^12 := by
    unfold labels
    have hh := (Nat.ceil_lt_add_one (a := (24:ℝ)^S.card * log (4*(modulus S : ℝ)))
      (mul_nonneg (by positivity) (by linarith [hlogpos]))).le
    refine hh.trans ?_
    have hh' := mul_le_mul hpow24 hs (by linarith : 0 ≤ log (4*(modulus S : ℝ))) (by positivity)
    have hp : (2 : ℝ) ≤ L^12 := le_trans (by norm_num : (2:ℝ) ≤ 2^12)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith) _)
    have hpowEq : L^10 * (L^2 / 2) = L^12/2 := by ring
    nlinarith
  have hrlo : 2 ≤ labels S := by
    have hh : (1 : ℝ) ≤ (24:ℝ)^S.card := one_le_pow₀ (by norm_num)
    have ht : 1 < (24:ℝ)^S.card * log (4*(modulus S : ℝ)) :=
      hlogpos.trans_le (by simpa using mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ log (4*(modulus S : ℝ))))
    have hnat := Nat.le_ceil ((24:ℝ)^S.card * log (4*(modulus S : ℝ)))
    have hf : (1 : ℝ) < (labels S : ℝ) := ht.trans_le hnat
    exact Nat.succ_le_iff.mpr (by exact_mod_cast hf)
  refine ⟨S,hS,hgap0,hgap,by linarith,by simpa [L, Nat.cast_add] using hpmax,hpow2,hrlo,hrc⟩

/-- Complementary prime axes cost at most the Mertens product times
one plus the gap from two, plus two for the integer rounding. -/
theorem ceiling_product_bound {S T : Finset ℕ} (hST : S ⊆ T)
    (hp : ∀ p ∈ T, p.Prime) :
    (↑(2 * ⌈Boundary.euler (T \ S)⌉₊ : ℕ) : ℝ) ≤
      (1 + gap S) * Boundary.euler T + 2 := by
  have hpos : 0 < Boundary.euler (T \ S) := euler_pos_of_primes (fun p hp' => hp p (mem_sdiff.mp hp').1)
  have hSpos := euler_pos_of_primes (fun p hp' => hp p (hST hp'))
  have hprod : Boundary.euler (T \ S) * Boundary.euler S = Boundary.euler T := by
    unfold Boundary.euler
    exact prod_sdiff hST
  have hE : (1 + gap S) * Boundary.euler T = 2 * Boundary.euler (T \ S) := by
    unfold gap
    rw [ratioInv_eq_inv, ← hprod]
    field_simp; ring
  have hceil := (Nat.ceil_lt_add_one hpos.le).le
  rw [hE, Nat.cast_mul]
  push_cast
  linarith

/-- Natural cutoff used for rough primes; the rounding is harmless
because the axes are prime integers. -/
def cutoff (H : ℕ) : ℕ := ⌊(H : ℝ)^2 * (log (H : ℝ))^50⌋₊

/-- All arithmetic parameters and the exact error scale in one
eventual statement. This does not assert existence of the rectangle
coloring or the needed count of rough relations. -/
theorem final_parameter_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∃ S : Finset ℕ,
      legal S ∧ 0 < gap S ∧ gap S ≤ 1 / log (H : ℝ) ∧
      (S.card : ℝ) ≤ 3 * log (log (H : ℝ)) ∧
      (2 : ℝ) ^ S.card ≤ (log (H : ℝ)) ^ 3 ∧
      2 ≤ labels S ∧ (labels S : ℝ) ≤ (log (H : ℝ)) ^ 12 ∧
      S ⊆ Boundary.primesTo (cutoff H) ∧
      (↑(2 * ⌈Boundary.euler (Boundary.primesTo (cutoff H) \ S)⌉₊ : ℕ) : ℝ) ≤
        2 * exp eulerMascheroniConstant * log ((H : ℝ)+1) +
          C * log (log (3*(H : ℝ))) := by
  obtain ⟨K,hp⟩ := colouring_parameters
  obtain ⟨D,hD,hM⟩ := ColourMertens.euler_prefix_bound
  let A := exp eulerMascheroniConstant
  have hA : 0 < A := exp_pos _
  let C := 102*A + 2*D + 2
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,?_⟩
  have hlogH : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp,eventually_ge_atTop K,eventually_ge_atTop 2,hlogH.eventually_ge_atTop 5]
    with H ⟨S,hlegal,hd,hgap,hk,hps,h2k,hr2,hr12⟩ hHK h2 hL5
  let L := log (H : ℝ)
  let y := (H : ℝ)^2 * L^50
  let Y := cutoff H
  have hH : 0 < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast h2
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL : 0 ≤ log L := log_nonneg hL1
  have hLle : L ≤ H := by
    dsimp [L]
    linarith [log_le_sub_one_of_pos hH]
  have hy_ge : (H : ℝ)^2 ≤ y := by
    dsimp [y]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hL1)
  have hY2 : 2 ≤ Y := by
    apply (Nat.le_floor_iff (by dsimp [y]; positivity : 0 ≤ y)).mpr
    change (2:ℝ) ≤ y
    nlinarith [hy_ge]
  have hY_le : (Y : ℝ) ≤ y := Nat.floor_le (show 0 ≤ y by dsimp [y]; positivity)
  have hS : S ⊆ Boundary.primesTo Y := by
    intro p hp
    refine Boundary.mem_primesTo.mpr ⟨?_,(hlegal p hp).1⟩
    apply (Nat.le_floor_iff (by dsimp [y]; positivity : 0 ≤ y)).mpr
    change (p : ℝ) ≤ y
    calc
      _ ≤ (K:ℝ)*L := hps p hp
      _ ≤ (H:ℝ)*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hHK) hL0.le
      _ ≤ (H:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_left hLle hH.le]
      _ ≤ _ := hy_ge
  let E := Boundary.euler (Boundary.primesTo Y)
  have hE0 : 0 < E := euler_pos_of_primes (fun p hp => (Boundary.mem_primesTo.mp hp).2)
  have hE : E ≤ A*(2*L + 50*log L) + D := by
    have hy := log_le_log (by exact_mod_cast (show 0 < Y by omega)) hY_le
    have hD' := (abs_le.mp (hM Y hY2)).2
    have hy' : log y = 2*L+50*log L := by
      dsimp [y]
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
      norm_num [L]
    rw [hy'] at hy
    nlinarith [mul_le_mul_of_nonneg_left hy hA.le]
  have hD0 : D ≤ D*L := by nlinarith [mul_nonneg hD (show 0 ≤ L-1 by linarith)]
  have hlle : log L ≤ L := by linarith [log_le_sub_one_of_pos hL0]
  have hscale : E ≤ (52*A+D)*L := by
    nlinarith [mul_le_mul_of_nonneg_left hlle hA.le]
  have hgapE : gap S * E ≤ 52*A+D := by
    calc
      _ ≤ (1 / L) * E := mul_le_mul_of_nonneg_right hgap hE0.le
      _ ≤ (1 / L) * ((52*A+D)*L) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by field_simp
  have hH1 : L ≤ log ((H : ℝ)+1) := log_le_log hH (by linarith)
  have hL3 : L ≤ log (3*(H : ℝ)) := log_le_log hH (by linarith)
  have hLL3 : log L ≤ log (log (3*(H : ℝ))) := log_le_log hL0 hL3
  have hLL31 : 1 ≤ log (log (3*(H : ℝ))) := by
    have he : exp 1 ≤ L := by linarith [exp_one_lt_d9]
    simpa only [log_exp] using log_le_log (exp_pos 1) (he.trans hL3)
  have hb := ceiling_product_bound hS (fun p hp => (Boundary.mem_primesTo.mp hp).2)
  refine ⟨S,hlegal,hd,hgap,hk,h2k,hr2,hr12,hS,hb.trans ?_⟩
  change (1+gap S)*E+2 ≤ 2*A*log ((H:ℝ)+1)+C*log (log (3*(H:ℝ)))
  calc
    _ ≤ A*(2*L+50*log L)+52*A+2*D+2 := by nlinarith
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hH1 hA.le
      have h₂ := mul_le_mul_of_nonneg_left hLL3 hA.le
      have h₃ := mul_le_mul_of_nonneg_left hLL31 (show 0 ≤ 52*A+2*D+2 by positivity)
      dsimp [C]
      nlinarith

end
end Unity.PrimeDivisor
