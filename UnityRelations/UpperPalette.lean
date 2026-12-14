module

public import UnityRelations.ActualRectangles
public import UnityRelations.PrimePalette
public import UnityRelations.SquarefreePalette
public import UnityRelations.RelationLabels
public import UnityRelations.RelationAxes
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

open Finset Filter Real
namespace Unity.UpperPalette
open CyclotomicBox Colouring13
noncomputable section
set_option maxHeartbeats 600000

section Combine
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
  (n : P → ℕ) (m : Q → ℕ)

theorem combine {H : ℕ} {A B : Type*}
    (a : Digits n → A) (b : Digits m → B)
    (ha : ∀ i, LinearIndepOn ℚ (PrimeCycle.value n) {x | a x = i})
    (hb : ∀ j, ColourTransfer.BoundedIndependent H (PrimeCycle.value m) {y | b y = j})
    (hp : ∀ p, (Sum.elim n m p + 1).Prime)
    (hc : ∀ p q, p ≠ q → (Sum.elim n m p + 1).Coprime (Sum.elim n m q + 1))
    (i : A × B) :
    ColourTransfer.BoundedIndependent H (PrimeCycle.value (Sum.elim n m))
      {z | Prod.map a b ((CyclotomicProduct.joined n m).symm z) = i} := by
  classical
  intro c hH hs hz z
  let f (x : Digits n) (y : Digits m) := c (CyclotomicProduct.join n m (x,y))
  have hs' (x : Digits n) (y : Digits m) :
      a x ≠ i.1 ∨ b y ≠ i.2 → f x y = 0 := by
    intro h
    apply hs
    change Prod.map a b ((CyclotomicProduct.joined n m).symm
      (CyclotomicProduct.joined n m (x,y))) ≠ i
    rw [Equiv.symm_apply_apply]
    exact fun e => h.elim (fun h' => h' (congrArg Prod.fst e)) (fun h' => h' (congrArg Prod.snd e))
  have hf : CyclotomicProduct.split n m f = c := by
    funext p
    exact congrArg c ((CyclotomicProduct.joined n m).apply_symm_apply p)
  have hzero : PrimeCycle.total (Sum.elim n m) (CyclotomicProduct.split n m f) = 0 := by
    rw [hf]
    simpa only [PrimeCycle.total, Rat.smul_def, Rat.cast_intCast] using hz
  have hrows := CyclotomicProduct.independent_left n m f _ (ha i.1)
    (fun x y hx => hs' x y (Or.inl hx)) hp hc
    ((CyclotomicProduct.total_split n m f).symm.trans hzero)
  let xy := (CyclotomicProduct.joined n m).symm z
  have hfzero := hb i.2 (f xy.1) (fun y => hH _) (fun y hy => hs' xy.1 y (Or.inr hy)) (by
    simpa only [PrimeCycle.total, Rat.smul_def, Rat.cast_intCast] using hrows xy.1) xy.2
  change c (CyclotomicProduct.joined n m ((CyclotomicProduct.joined n m).symm z)) = 0 at hfzero
  rwa [Equiv.apply_symm_apply] at hfzero
end Combine

section Cyclic
variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ)

theorem restrict_cyclic {H q d : ℕ} (_hq : 0 < q)
    (hco : ∀ p r, p ≠ r → (n p+1).Coprime (n r+1))
    (hd : d ∣ CyclotomicRank.order n)
    (a : Digits n → Fin q)
    (ha : ∀ i, ColourTransfer.BoundedIndependent H (PrimeCycle.value n) {x | a x = i}) :
    ∃ c : Root → Fin q, ∀ i, Independent H {z | (z : ℂ)^d = 1 ∧ c z = i} := by
  classical
  let e := PrimeCycle.embed n hco
  let idx := Function.invFun e
  let c : Root → Fin q := fun z => a (idx z)
  refine ⟨c,?_⟩
  have hidx (z : Root) (hz : (z : ℂ)^d = 1) : e (idx z) = z := by
    obtain ⟨k,hk⟩ := hd
    have hn : (z : ℂ)^CyclotomicRank.order n = 1 := by rw [hk,pow_mul,hz,one_pow]
    obtain ⟨x,hx⟩ := CyclotomicRank.value_surj_on n hco hn
    exact Function.invFun_eq ⟨x,Subtype.ext hx⟩
  intro j T hT f hbound hsum z hz
  let C : Digits n → ℤ := fun x => if e x ∈ T then f (e x) else 0
  have hc (x) : |C x| ≤ (H : ℤ) := by
    by_cases hx : e x ∈ T
    · simpa [C,hx] using hbound (e x) hx
    · simp [C,hx]
  have hs (x) (hx : x ∉ {x | a x = j}) : C x = 0 := by
    by_cases h : e x ∈ T
    · have he := (hT h).2
      change a (idx (e x)) = j at he
      rw [show idx (e x) = x from Function.leftInverse_invFun e.injective x] at he
      exact (hx he).elim
    · simp [C,h]
  let U := univ.filter fun x : Digits n => e x ∈ T
  have hUT : U.map e = T := by
    ext t
    simp only [U,Finset.mem_map,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨_,hx,he⟩ => he ▸ hx, fun ht => ⟨idx t, by rwa [hidx t (hT ht).1], hidx t (hT ht).1⟩⟩
  have hz' : (∑ x, (C x : ℚ) • PrimeCycle.value n x) = 0 := by
    calc
      _ = ∑ x ∈ U, (C x : ℚ) • PrimeCycle.value n x := by
        symm
        apply sum_subset (subset_univ _)
        intro x _ hx
        have he : e x ∉ T := by simpa [U] using hx
        simp [C,he]
      _ = ∑ t ∈ U.map e, (f t : ℂ) * (t : ℂ) := by
        rw [sum_map]
        apply sum_congr rfl
        intro x hx
        have he : e x ∈ T := (mem_filter.mp hx).2
        simp only [C,he,ite_true,Rat.smul_def,Rat.cast_intCast]
        rfl
      _ = 0 := by rwa [hUT]
  have hh := ha j C hc hs hz' (idx z)
  simpa [C,hidx z (hT hz).1,hz] using hh
end Cyclic


def axes (T : Finset ℕ) (p : T) : ℕ := p.val - 1

private theorem axis_eq {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (p : T) :
    axes T p + 1 = p.val := by
  unfold axes
  have := (hT p p.property).two_le
  omega

private theorem axes_prime {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) (p : T) :
    (axes T p+1).Prime := by rw [axis_eq hT]; exact hT p p.property

private theorem axes_inj {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    Function.Injective fun p => axes T p+1 := by
  intro p r h
  change axes T p+1 = axes T r+1 at h
  rw [axis_eq hT,axis_eq hT] at h
  exact Subtype.ext h

private theorem joined_inj {P Q : Type*} {n : P → ℕ} {m : Q → ℕ}
    (hn : Function.Injective fun p => n p+1)
    (hm : Function.Injective fun q => m q+1)
    (hd : ∀ p q, n p+1 ≠ m q+1) :
    Function.Injective fun z => Sum.elim n m z + 1 := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (hn h)
    | inr y => exact (hd x y h).elim
  | inr x =>
    cases y with
    | inl y => exact (hd y x h.symm).elim
    | inr y => exact congrArg Sum.inr (hm h)

private theorem joined_prime {P Q : Type*} {n : P → ℕ} {m : Q → ℕ}
    (hn : ∀ p, (n p+1).Prime) (hm : ∀ q, (m q+1).Prime) (z : P ⊕ Q) :
    (Sum.elim n m z+1).Prime := by cases z with | inl p => exact hn p | inr q => exact hm q

private theorem pairwise_prime {P : Type*} {n : P → ℕ} (hp : ∀ p, (n p+1).Prime)
    (hi : Function.Injective fun p => n p+1) :
    ∀ p r, p ≠ r → (n p+1).Coprime (n r+1) :=
  fun p r h => (Nat.coprime_primes (hp p) (hp r)).mpr (hi.ne h)

private theorem order_join {P Q : Type*} [Fintype P] [Fintype Q] (n : P → ℕ) (m : Q → ℕ) :
    CyclotomicRank.order (Sum.elim n m) = CyclotomicRank.order n * CyclotomicRank.order m :=
  Fintype.prod_sum_type _

private theorem order_axes {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    CyclotomicRank.order (axes T) = ∏ p ∈ T,p := by
  unfold CyclotomicRank.order
  simp only [axis_eq hT]
  exact (Finset.prod_subtype T (fun _ => Iff.rfl) id).symm

private theorem factor_eq {p : ℕ} (hp : p.Prime) :
    (1-(p:ℝ)⁻¹)⁻¹ = (p:ℝ)/((p:ℝ)-1) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [show (1:ℝ)-(p:ℝ)⁻¹ = ((p:ℝ)-1)/(p:ℝ) by field_simp, inv_div]

private theorem order_le_ceil {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    CyclotomicRank.order (axes T) ≤ ⌈Boundary.euler T⌉₊ *
      (CyclotomicRank.order (axes T)).totient := by
  let n := axes T
  have hx := CyclotomicRank.totient_order n (axes_prime hT)
    (pairwise_prime (axes_prime hT) (axes_inj hT))
  have ht : (CyclotomicRank.order n).totient = ∏ p ∈ T,(p-1) := by
    rw [hx]
    change Fintype.card (∀ p : T, Fin (n p)) = _
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p : ℕ => p - 1)).symm
  have htR : ((CyclotomicRank.order n).totient : ℝ) = ∏ p ∈ T,((p:ℝ)-1) := by
    rw [ht,Nat.cast_prod (R := ℝ)]
    exact prod_congr rfl fun p hp => by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (hT p hp).one_lt.le)
  have hp : 0 < ((CyclotomicRank.order n).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (CyclotomicRank.order_pos n)
  have he : Boundary.euler T = (CyclotomicRank.order n : ℝ) /
      ((CyclotomicRank.order n).totient : ℝ) := by
    rw [htR,order_axes hT,Nat.cast_prod (R := ℝ),← prod_div_distrib]
    exact prod_congr rfl fun p hp => factor_eq (hT p hp)
  have h := Nat.le_ceil (Boundary.euler T)
  rw [he,div_le_iff₀ hp] at h
  have h' : (CyclotomicRank.order n : ℝ) ≤
      (⌈Boundary.euler T⌉₊ : ℝ) * ((CyclotomicRank.order n).totient : ℝ) := by
    rw [he]
    exact h
  exact_mod_cast h'

/-- Supply one hit-label for every finite set of rough prime axes. -/
def HasLabels (H Y : ℕ) (S : Finset ℕ) : Prop :=
  ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ Y < p) →
    ∃ label : Digits (axes R) → Fin (PrimeDivisor.labels S),
      ColourTransfer.Hits (2^S.card*H) (PrimeCycle.value (axes R)) label


theorem palette_of_labels {H Y : ℕ} {S : Finset ℕ}
    (hs : PrimeDivisor.legal S) (hne : S.Nonempty)
    (hSY : S ⊆ Boundary.primesTo Y) (hlab : HasLabels H Y S) :
    Palette H (2 * ⌈Boundary.euler (Boundary.primesTo Y \ S)⌉₊) := by
  classical
  let T := Boundary.primesTo Y \ S
  let q := ⌈Boundary.euler T⌉₊
  have hT (p) (hp : p ∈ T) : p ≤ Y ∧ p.Prime := Boundary.mem_primesTo.mp (mem_sdiff.mp hp).1
  have hq : 0 < q := by
    have h₁ := Boundary.one_le_euler (fun p hp => (hT p hp).2)
    have h₂ := Nat.le_ceil (Boundary.euler T)
    exact_mod_cast (show (0 : ℝ) < (q : ℝ) by linarith [le_trans h₁ h₂])
  apply SquarefreePalette.all_orders_of_squarefree
  intro d hd hsq
  let R := d.primeFactors.filter (Y < ·)
  have hR (p) (hp : p ∈ R) : p.Prime ∧ Y < p := by
    have h := mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp h.1).1,h.2⟩
  let n := ActualRectangles.axes S
  let m := axes R
  let w := axes T
  have hn (i) : n i+1 = ActualRectangles.descending S i := by
    unfold n ActualRectangles.axes
    have := (ActualRectangles.prime S hs i).two_le
    omega
  have hni : Function.Injective fun i => n i+1 := by
    intro x y h
    change n x+1 = n y+1 at h
    rw [hn,hn] at h
    exact Fin.rev_injective ((S.orderEmbOfFin rfl).injective h)
  have hp := joined_prime (ActualRectangles.axes_prime S hs)
    (axes_prime fun p hp => (hR p hp).1)
  have hi : Function.Injective fun z => Sum.elim n m z+1 := by
    apply joined_inj hni (axes_inj fun p hp => (hR p hp).1)
    intro x y
    rw [hn,axis_eq (fun p hp => (hR p hp).1) y]
    have hx := (Boundary.mem_primesTo.mp (hSY (ActualRectangles.prime_mem S x))).1
    have hy := (hR _ y.property).2
    omega
  have hc := pairwise_prime hp hi
  obtain ⟨base,shift,hrect,hind,hbox⟩ := ActualRectangles.data S hs hne
  obtain ⟨label,hlabel⟩ := hlab R hR
  let b := ActualTransfer.colour n m base shift label
  have hb j : ColourTransfer.BoundedIndependent H (PrimeCycle.value (Sum.elim n m))
      {y | b y = j} :=
    ActualTransfer.transfer n m H base (ActualRectangles.rectangle S) shift label
      hp hc hind hrect hbox (by simpa only [Fintype.card_fin] using hlabel) j
  have hwp := axes_prime (fun p hp => (hT p hp).2)
  have hwi := axes_inj (fun p hp => (hT p hp).2)
  obtain ⟨a,ha⟩ := PrimePalette.partition w hwp (pairwise_prime hwp hwi) q
    (order_le_ceil (fun p hp => (hT p hp).2))
  have hP := joined_prime hwp hp
  have hI : Function.Injective fun z => Sum.elim w (Sum.elim n m) z+1 := by
    apply joined_inj hwi hi
    intro x y
    rw [axis_eq (fun p hp => (hT p hp).2) x]
    cases y with
    | inl y =>
      change x.val ≠ n y+1
      rw [hn]
      intro e
      exact (mem_sdiff.mp x.property).2 (e ▸ ActualRectangles.prime_mem S y)
    | inr y =>
      change x.val ≠ m y+1
      rw [axis_eq (fun p hp => (hR p hp).1) y]
      have hx := (hT _ x.property).1
      have hy := (hR _ y.property).2
      omega
  have hC := pairwise_prime hP hI
  have hW : d ∣ CyclotomicRank.order (Sum.elim w (Sum.elim n m)) := by
    rw [order_join,order_join,ActualRectangles.order_eq_modulus S hs,
      order_axes (fun p hp => (hT p hp).2),order_axes (fun p hp => (hR p hp).1)]
    unfold PrimeDivisor.modulus
    have hprod : (∏ p ∈ T,p) * ∏ p ∈ S,p = ∏ p ∈ Boundary.primesTo Y,p := prod_sdiff hSY
    rw [← mul_assoc,hprod,← prod_union (f := fun p : ℕ => p) (disjoint_left.mpr (fun p hp hr =>
        (not_lt_of_ge (Boundary.mem_primesTo.mp hp).1) (hR p hr).2)),
      ← Nat.prod_primeFactors_of_squarefree hsq]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp'
    by_cases h : p ≤ Y
    · exact mem_union_left _ (Boundary.mem_primesTo.mpr ⟨h,(Nat.mem_primeFactors.mp hp').1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp',lt_of_not_ge h⟩)
  let e : Fin q × Fin 2 ≃ Fin (2*q) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let col := fun z => e (Prod.map a b ((CyclotomicProduct.joined w (Sum.elim n m)).symm z))
  apply restrict_cyclic _ (by positivity) hC hW col
  intro k
  have hh := combine w (Sum.elim n m) a b ha hb hP hC (e.symm k)
  intro coeff hcoeff hsup htotal
  apply hh coeff hcoeff _ htotal
  intro z hz
  apply hsup z
  exact fun hz' => hz (e.injective (show col z = e (e.symm k) from hz'.trans (e.apply_symm_apply k).symm))


theorem edge_array {R : Finset ℕ} {K : ℕ}
    {E : Finset (Digits (axes R))}
    (hE : E ∈ RelationLabels.edges K (PrimeCycle.value (axes R))) :
    ∃ c : Digits (axes R) → ℤ, RelationAxes.support (axes R) c = E ∧
      RelationAxes.Minimal (axes R) c ∧ ∀ x, |c x| ≤ (K : ℤ) := by
  classical
  let n := axes R
  obtain ⟨hne,a,ha,hsum,hmin⟩ := hE
  let c := RelationAxes.mask n a (↑E : Set (Digits n))
  have hc : RelationAxes.support n c = E := by
    ext t
    rw [RelationAxes.mem_support]
    by_cases ht : t ∈ E
    · simp [c,RelationAxes.mask,ht,(ha t ht).1]
    · simp [c,RelationAxes.mask,ht]
  have ht {U : Finset (Digits n)} (hU : U ⊆ E) :
      PrimeCycle.total n (RelationAxes.mask n c (↑U : Set (Digits n))) =
        ∑ x ∈ U, (a x : ℚ) • PrimeCycle.value n x := by
    classical
    rw [PrimeCycle.total]
    calc
      _ = ∑ x ∈ U, (RelationAxes.mask n c (↑U : Set (Digits n)) x : ℂ) * PrimeCycle.value n x := by
        symm
        refine sum_subset (f := fun x : Digits n =>
          (RelationAxes.mask n c (↑U : Set (Digits n)) x : ℂ) * PrimeCycle.value n x)
          (subset_univ U) ?_
        intro x _ hx
        simp [RelationAxes.mask,hx]
      _ = _ := sum_congr rfl fun x hx => by
        simp [RelationAxes.mask,c,hx,hU hx,Rat.smul_def]
  have htE : RelationAxes.mask n c (↑E : Set (Digits n)) = c := by
    funext x
    by_cases hx : x ∈ E <;> simp [RelationAxes.mask,c,hx]
  have hzero : PrimeCycle.total n c = 0 := by
    rw [← htE, ht (Subset.rfl), hsum]
  have hne0 : c ≠ 0 := by
    obtain ⟨x,hx⟩ := hne
    intro h0
    have h := congrFun h0 x
    exact (ha x hx).1 (by simpa [c, RelationAxes.mask, hx] using h)
  have hminimal : RelationAxes.Minimal n c := by
    refine ⟨hzero,hne0,?_⟩
    intro U hU
    let F := E.filter fun x => x ∈ U
    have hmask : RelationAxes.mask n c U = RelationAxes.mask n c (↑F : Set (Digits n)) := by
      funext x
      by_cases hx : x ∈ E <;> by_cases hu : x ∈ U <;>
      simp [RelationAxes.mask,c,F,hx,hu]
    by_cases hf0 : F.Nonempty
    · right
      have hf := filter_subset (fun x => x ∈ U) E
      by_cases hfE : F = E
      · rw [hmask,hfE,htE]
      · exact (hmin F (Finset.ssubset_iff_subset_ne.mpr ⟨hf,hfE⟩) hf0
          (by rwa [hmask,ht hf] at hU)).elim
    · left
      rw [hmask,not_nonempty_iff_eq_empty.mp hf0]
      ext x
      simp [RelationAxes.mask]
  refine ⟨c,hc,hminimal,?_⟩
  intro x
  by_cases hx : x ∈ E
  · simpa [c, RelationAxes.mask,hx] using (ha x hx).2
  · simp [c,RelationAxes.mask,hx]

private theorem edge_large {R : Finset ℕ} {Y K : ℕ} (hR : ∀ p ∈ R, p.Prime ∧ Y < p)
    {E : Finset (Digits (axes R))}
    (hE : E ∈ RelationLabels.edges K (PrimeCycle.value (axes R))) :
    Y+1 ≤ E.card := by
  classical
  let n := axes R
  obtain ⟨c,hc,hminimal,_⟩ := edge_array hE
  have hne := hE.1
  obtain ⟨x,hx⟩ := hne
  have hy : ∃ y ∈ E, x ≠ y := by
    by_contra! hl
    have herr : E = {x} := by
      ext y
      exact ⟨fun h => mem_singleton.mpr (hl y h).symm,
        fun h => (mem_singleton.mp h).symm ▸ hx⟩
    have hNZ := (PrimeCycle.root n x).property.ne_zero
    obtain ⟨_,a,ha,hsum,_⟩ := hE
    have hz : (a x : ℂ) * PrimeCycle.value n x = 0 := by
      simpa [herr,Rat.smul_def] using hsum
    exact (ha x hx).1 (Int.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hNZ))
  obtain ⟨y,hy,hxy⟩ := hy
  have hh : ∃ p : R, x p ≠ y p := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨p,hp⟩ := hh
  have hpp := axes_prime fun p hp => (hR p hp).1
  have hB := RelationAxes.axis_bound n hpp (pairwise_prime hpp (axes_inj fun p hp => (hR p hp).1))
    hminimal (hc ▸ hx) (hc ▸ hy) hp
  rw [hc,axis_eq (fun p hp => (hR p hp).1)] at hB
  exact (hR _ p.property).2.trans_le hB

open scoped Classical in
private theorem incident_mem {G : Type*} [DecidableEq G]
    {E : Set (Finset G)} {S : Finset G} {v : G} {e : Finset G}
    (h : e ∈ LabelForcing.incident E S v) : e ∈ E ∧ v ∈ e := by
  simp only [LabelForcing.incident, Finset.mem_filter] at h
  exact h.2

/-- Bounding rooted coefficient arrays implies the incidence estimate on
minimal supports, without paying for any coefficient choices in the labels. -/
theorem incidence_of_rooted_arrays {R : Finset ℕ} {K : ℕ} {A : ℝ}
    (hcount : ∀ j (F : Finset (Digits (axes R) → ℤ)),
      (∀ c ∈ F, RelationAxes.Minimal (axes R) c ∧ c 0 ≠ 0 ∧
        (RelationAxes.support (axes R) c).card = j ∧
        ∀ x, |c x| ≤ (K : ℤ)) → (F.card : ℝ) ≤ A^j) :
    RelationLabels.IncidenceBound (RelationLabels.edges K (PrimeCycle.value (axes R))) A := by
  classical
  intro S v _ j
  let E := (LabelForcing.incident (RelationLabels.edges K (PrimeCycle.value (axes R))) S v).filter
    (fun e => e.card = j)
  have hmem (t : E) : t.val ∈ RelationLabels.edges K (PrimeCycle.value (axes R)) ∧ v ∈ t.val :=
    incident_mem (mem_filter.mp t.property).1
  choose c hc hmin hK using fun t : E => edge_array (hmem t).1
  let n := axes R
  let f : E → Digits n → ℤ := fun t => RelationAxes.translate n v (c t)
  have hi : Function.Injective f := by
    intro t u he
    apply Subtype.ext
    have hcu : c t = c u := by
      have h := congrArg (RelationAxes.translate n (-v)) he
      simpa only [f,RelationAxes.translate_cancel] using h
    rw [← hc t,← hc u,hcu]
  let F := E.attach.map ⟨f,hi⟩
  have hcard : F.card = E.card := by simp [F]
  rw [← hcard]
  apply hcount j F
  intro d hd
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hd
  have heq : RelationAxes.support n (f t) = t.val.map (Equiv.addRight (-v)).toEmbedding := by
    ext x
    rw [RelationAxes.mem_support,Finset.mem_map]
    constructor
    · intro h
      refine ⟨x+v, ?_, by simp [add_assoc]⟩
      rw [← hc t,RelationAxes.mem_support]
      exact h
    · rintro ⟨y,hy,he⟩
      have h : y + -v = x := he
      change c t (x+v) ≠ 0
      rw [← h,add_assoc,neg_add_cancel,add_zero,← RelationAxes.mem_support, hc]
      exact hy
  refine ⟨RelationAxes.minimal_translate n (hmin t) v,?_,?_,fun x => hK t (x+v)⟩
  · change c t (0+v) ≠ 0
    rw [zero_add,← RelationAxes.mem_support,hc]
    exact (hmem t).2
  · change (RelationAxes.support n (f t)).card = j
    rw [heq,card_map]
    exact (mem_filter.mp t.property).2



private theorem geometric_budget {G : Type*} [DecidableEq G] {E : Set (Finset G)}
    {q L : ℕ} {A : ℝ} (hq : 2 ≤ q) (hA0 : 0 ≤ A)
    (hA : A ≤ 1 + 1 / (4*(q:ℝ))) (hL : 32*(q:ℝ)^4 ≤ L)
    (hsize : ∀ e ∈ E, L ≤ e.card) (hinc : RelationLabels.IncidenceBound E A) :
    LabelForcing.Budget E q ((q:ℝ)-1/2) := by
  let Q := (q:ℝ)
  let r := Q-1/2
  let x := 1/(4*Q)
  let theta := A * ((Q-1)/r)
  have hQ : 2 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hr : 0 < r := by unfold r; linarith
  have hQ0 : 0 < Q := by linarith
  have hx : 0 < x := by unfold x; positivity
  have heq : theta = A * (((q-1 : ℕ):ℝ) / r) := by
    simp only [theta, Q, Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  -- The deletion count uses q-1 choices; reserve half a color in the
  -- growth rate so that this ratio is strictly less than one.
  have hθ : theta ≤ 1-x := by
    have hmul := mul_le_mul_of_nonneg_right hA (show 0 ≤ (Q-1)/r from
      div_nonneg (by linarith) hr.le)
    change theta ≤ (1+x)*((Q-1)/r) at hmul
    refine hmul.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hr]
    have hxx : x*Q = 1/4 := by unfold x; field_simp
    dsimp [r]
    nlinarith only [hxx,hx]
  have hθ0 : 0 ≤ theta := by unfold theta; exact mul_nonneg hA0 (div_nonneg (by linarith) hr.le)
  have hL0 : 0 < L := by
    have hpos : 0 < (L:ℝ) := (by positivity : 0 < 32*Q^4).trans_le hL
    exact_mod_cast hpos
  have hp : theta ^ L ≤ 1/(1+(L:ℝ)*x) := by
    have ht : theta*(1+x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hθ (by positivity : 0 ≤ 1+x)
      nlinarith only [this,sq_nonneg x]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ theta*(1+x)) ht L
    rw [mul_pow,one_pow] at hpow
    have hbern := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) L
    have key := (mul_le_mul_of_nonneg_left hbern (pow_nonneg hθ0 L)).trans hpow
    exact (le_div_iff₀ (by positivity)).mpr key
  have hcut : theta < 1 := by linarith
  have hxQ : (4*Q)*x = 1 := by unfold x; field_simp
  have hLx : 8*Q^3 ≤ (L:ℝ)*x := by
    have hmul := mul_le_mul_of_nonneg_right hL hx.le
    change 32*Q^4*x ≤ _ at hmul
    rwa [show 32*Q^4*x = 8*Q^3*(4*Q*x) by ring,hxQ,mul_one] at hmul
  have hrate : Q*r*theta^L/(1-theta) ≤ 1/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-theta)).mpr
    have hp' := mul_le_mul_of_nonneg_left hp (mul_nonneg hQ0.le hr.le)
    refine hp'.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 1+(L:ℝ)*x)]
    have H1 : Q*r ≤ Q^2 := by dsimp [r]; nlinarith
    have H2 : Q^2 ≤ (x/2)*(1+(L:ℝ)*x) := by
      have hh := mul_le_mul_of_nonneg_left hLx hx.le
      have hh' : x*(8*Q^3) = 2*Q^2 := by
        rw [show x*(8*Q^3) = 2*Q^2*(4*Q*x) by ring,hxQ,mul_one]
      rw [hh'] at hh
      nlinarith only [hh,hx,sq_nonneg Q]
    have H3 := mul_le_mul_of_nonneg_right (show x/2 ≤ 1/2*(1-theta) by linarith) (by positivity : 0 ≤ 1+(L:ℝ)*x)
    exact H1.trans (H2.trans H3)
  apply RelationLabels.budget_of_incidence hA0 hr heq hcut hL0 hsize hinc
  change Q*r*theta^L/(1-theta) ≤ Q-r
  convert hrate using 1; dsimp [r]; ring

/-- Uniform local counting estimate on finite sets of rough prime axes.
The estimate for all smaller induced subgraphs is supplied as an incidence
bound, so that only minimal supports, not coefficient assignments, appear. -/
def RoughIncidence : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
    ∀ (R : Finset ℕ) (K : ℕ), (∀ p ∈ R, p.Prime ∧ PrimeDivisor.cutoff H < p) →
      (K : ℝ) ≤ (H : ℝ)*(log (H : ℝ))^3 →
      RelationLabels.IncidenceBound (RelationLabels.edges K (PrimeCycle.value (axes R)))
        (1+D/(log (H : ℝ))^15)

theorem target_of_rough_incidence (hrough : RoughIncidence) : Target := by
  obtain ⟨D,hD,hrough⟩ := hrough
  obtain ⟨C,hC,hbudget⟩ := PrimeDivisor.final_parameter_budget
  apply ColourGlue.target_of_eventual_palettes hC
  have hlog : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hrough,hbudget,hlog.eventually_ge_atTop (max 32 (8*D+1)),eventually_ge_atTop 2]
    with H hrough hbudget hLg hH
  obtain ⟨S,hS,hgap0,hgap,hcard,h2pow,hr2,hr12,hSY,hupper⟩ := hbudget
  let L := log (H:ℝ)
  let Y := PrimeDivisor.cutoff H
  have hL32 : 32 ≤ L := le_trans (le_max_left _ _) hLg
  have hLD : 8*D+1 ≤ L := le_trans (le_max_right _ _) hLg
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hS0 : S.Nonempty := by
    by_contra! h
    have hgap1 : PrimeDivisor.gap S = 1 := by
      rw [h]; norm_num [PrimeDivisor.gap,PrimeDivisor.ratioInv]
    rw [hgap1] at hgap
    have hLg' := (le_div_iff₀ hL0).mp hgap
    linarith
  have hH0 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  let q := 2*PrimeDivisor.labels S
  have hq : 2 ≤ q := by omega
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqL : (q:ℝ) ≤ 2*L^12 := by
    dsimp [q]
    push_cast
    linarith only [hr12]
  have hA : 1+D/L^15 ≤ 1 + 1/(4*(q:ℝ)) := by
    apply add_le_add_right
    apply (div_le_div_iff₀ (by positivity : 0 < L^15) (by positivity : 0 < 4*(q:ℝ))).mpr
    have hs₁ : D*(4*(q:ℝ)) ≤ (8*D)*L^12 := by
      have := mul_le_mul_of_nonneg_left hqL (show 0 ≤ 4*D by positivity)
      nlinarith only [this]
    have hs₂ : (8*D)*L^12 ≤ L^15 := by
      rw [show L^15 = L^3 * L^12 by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := pow_le_pow_right₀ hL1 (show (1:ℕ) ≤ 3 by omega)
      rw [pow_one] at hh
      linarith only [hLD,hh]
    simpa [one_mul] using hs₁.trans hs₂
  have hY : 32*(q:ℝ)^4 ≤ ((Y+1 : ℕ) : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq0.le hqL 4) (show (0:ℝ) ≤ 32 by norm_num)
    have h₁' : 32*(q:ℝ)^4 ≤ 512*L^48 := by
      rwa [show 32*(2*L^12)^4 = 512*L^48 by ring] at h₁
    have h₂ : 512*L^48 ≤ L^50 := by
      rw [show L^50 = L^2*L^48 by ring]
      have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 32 by norm_num) hL32 2
      exact mul_le_mul_of_nonneg_right (by linarith : (512:ℝ) ≤ L^2) (by positivity)
    have h₃ : L^50 ≤ (H:ℝ)^2 * L^50 := by
      have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hH0 2
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have h₄ : (H:ℝ)^2 * L^50 < ((Y+1 : ℕ):ℝ) := by
      simpa [Y, PrimeDivisor.cutoff, L] using Nat.lt_floor_add_one ((H:ℝ)^2 * L^50)
    exact h₁'.trans (h₂.trans (h₃.trans h₄.le))
  refine ⟨2*⌈Boundary.euler (Boundary.primesTo Y \ S)⌉₊,
    palette_of_labels hS hS0 hSY ?_, hupper⟩
  intro R hR
  let K := 2^S.card * H
  have hK : (K:ℝ) ≤ (H:ℝ)*L^3 := by
    dsimp [K]
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h2pow (by positivity)
  obtain ⟨label,hlabel⟩ := RelationLabels.hits_of_budget
    (M := K) (v := PrimeCycle.value (axes R)) (q := q) (r := (q:ℝ)-1/2)
    (by omega) (by
      have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    (geometric_budget hq (by positivity) hA hY (fun _ he => edge_large hR he) (hrough R K hR hK))
  exact ⟨fun x => (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (PrimeDivisor.labels S)) (label x)) :
    Fin (PrimeDivisor.labels S) × Fin 2).1, fun b hb hz hn t => by
      let e : Fin (PrimeDivisor.labels S) × Fin 2 ≃ Fin q :=
        finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
      obtain ⟨g,hg,hbg⟩ := hlabel b hb hz hn (e (t,0))
      refine ⟨g, ?_, hbg⟩
      change (e.symm (label g)).1 = t
      rw [hg,e.symm_apply_apply]⟩

/-- Final interface to a compression bound of the form exp(D*j/log(H)^15). -/
theorem target_of_rooted_exponential {D : ℝ} (hD : 0 ≤ D)
    (hrough : ∀ᶠ H : ℕ in atTop,
      ∀ (R : Finset ℕ) (K : ℕ), (∀ p ∈ R, p.Prime ∧ PrimeDivisor.cutoff H < p) →
      (K : ℝ) ≤ (H : ℝ)*(log (H : ℝ))^3 →
      ∀ j (F : Finset (Digits (axes R) → ℤ)),
        (∀ c ∈ F, RelationAxes.Minimal (axes R) c ∧ c 0 ≠ 0 ∧
          (RelationAxes.support (axes R) c).card = j ∧ ∀ x, |c x| ≤ (K : ℤ)) →
        (F.card : ℝ) ≤ exp ((D/log (H:ℝ)^15) * j)) : Target := by
  apply target_of_rough_incidence
  refine ⟨2*D,by positivity,?_⟩
  have hlog : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hrough,hlog.eventually_ge_atTop (2*D+1)] with H hrough hL
  intro R K hR hK
  apply incidence_of_rooted_arrays
  intro j F hF
  let x := D/(log (H:ℝ))^15
  have hL1 : 1 ≤ log (H:ℝ) := by linarith
  have hL0 : 0 < log (H:ℝ) := by linarith
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx : x ≤ 1/2 := by
    unfold x
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := pow_le_pow_right₀ hL1 (show (1:ℕ) ≤ 15 by omega)
    rw [pow_one] at hh
    linarith
  have he : exp x ≤ 1+2*x := by
    have hbase : 0 < 1-x := by linarith
    have h := add_one_le_exp (-x)
    have h' := mul_le_mul_of_nonneg_right h (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h'
    have hh : exp x ≤ 1/(1-x) := by
      apply (le_div_iff₀ hbase).mpr
      linarith only [h']
    refine hh.trans ((div_le_iff₀ hbase).mpr ?_)
    have hm := mul_nonneg hx0 (show 0 ≤ 1-2*x by linarith)
    nlinarith only [hm]
  refine (hrough R K hR hK j F hF).trans ?_
  change exp (x*(j:ℝ)) ≤ (1+(2*D)/(log (H:ℝ))^15)^j
  rw [mul_comm x,exp_nat_mul, mul_div_assoc]
  exact pow_le_pow_left₀ (exp_pos x).le he j

end
end Unity.UpperPalette
