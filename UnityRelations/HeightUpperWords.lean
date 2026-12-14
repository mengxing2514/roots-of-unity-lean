module

public import UnityRelations.HeightUpperFloor
public import UnityRelations.PrimeWordBound

@[expose] public section

noncomputable section
namespace Unity.HeightUpper.Scalar

open Unity.Correlation Finset
open scoped Classical

open Unity.WeightedField Unity.CyclotomicSlice Unity.HeavyRows Unity.MomentInduction
open Unity.HeightUpper.Harmonic

/-- The label is the actual signed integer multiplying a root. -/
def coeff (j : ℤ) : ℂ := j

def Distinct (s : Word ℤ) : Prop := (s.map Prod.snd).Nodup

/-- Sum of the ceilings, without expanding coefficients into repeated roots. -/
def cost (H : ℕ) : Word ℤ →+ ℕ where
  toFun s := (s.map (fun z => depth H z.1)).sum
  map_zero' := by simp
  map_add' _ _ := by simp

/-- A normalized, minimally vanishing coefficient array on a fixed order. -/
structure Block (m : ℕ) (s : Word ℤ) : Prop where
  on : On m s
  unique : Distinct s
  anchor : ∃ b, (b, 1) ∈ s
  nz : ∀ i ∈ s, i.1 ≠ 0
  vanishing : (values coeff s).sum = 0
  proper : ∀ u : Word ℤ, u ≤ s → u ≠ s → Unity.Words.Free (values coeff u)

def Admissible (H n m : ℕ) (s : Word ℤ) : Prop := Block m s ∧ cost H s ≤ n

abbrev Realisation (m : ℕ) (M : Model) :=
  Embedding (⊥ : IntermediateField ℚ ℂ) m coeff M

/-- The induction can retain exactly one integer per occupied position. -/
def Dom (H : ℕ) {n : ℕ} {M : Model} (e : Realisation n M) (r : ℝ) : Prop :=
  ∀ (v : M.G) (A : Finset (Word ℤ)),
    (∀ s ∈ A, Good n coeff (e.emb v) s ∧ Distinct s) →
    (∑ s ∈ A, r ^ cost H s) ≤ M.f v

variable {n p m H : ℕ} {s : Word ℤ}

theorem cost_pos (H : ℕ) (hs : s ≠ 0) : 0 < cost H s := by
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hz
  change 0 < ((z ::ₘ u).map (fun z => depth H z.1)).sum
  rw [Multiset.map_cons, Multiset.sum_cons]
  exact Nat.add_pos_left (depth_pos _ _) _

theorem rows_cost (H : ℕ) (S : Slice n p) (s : Word ℤ) :
    cost H s = ∑ i, cost H (row S s i) := by
  refine (congrArg (cost H) (layer_sum S s)).symm.trans ((map_sum _ _ _).trans ?_)
  apply sum_congr rfl
  intro i _
  simp [cost, row, Multiset.map_map]

theorem row_distinct (S : Slice n p) (hs : On (n*p) s) (hd : Distinct s) (i : Fin p) :
    Distinct (row S s i) := by
  have hn : Distinct (layer S s i) :=
    Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ _)) hd
  rw [← row_restore S hs i, Distinct, Multiset.map_map] at hn
  apply Multiset.Nodup.of_map (f := fun x => S.u i * x)
  rw [Multiset.map_map]
  exact hn

theorem row_mass (H : ℕ) (S : Slice n p) (A : Finset (Word ℤ))
    (hA : ∀ s ∈ A, On (n * p) s) {r : ℝ} (hr : 0 ≤ r) :
    ∑ s ∈ A, r ^ cost H s ≤ ∏ i, ∑ t ∈ A.image (fun s => row S s i), r ^ cost H t := by
  let T (i : Fin p) := A.image (fun s => row S s i)
  have hinj : Set.InjOn (row S) A := fun s hs t ht => rows_inj S (hA s hs) (hA t ht)
  have sub : A.image (row S) ⊆ Fintype.piFinset T := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨s, hs, rfl⟩
  rw [Finset.prod_univ_sum (κ := fun _ => Word ℤ) T (fun _ t => r ^ cost H t)]
  calc
    _ = ∑ f ∈ A.image (row S), ∏ i, r ^ cost H (f i) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_pow_eq_pow_sum, ← rows_cost]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => pow_nonneg hr _


theorem fresh (m : ℕ) : Fresh (⊥ : IntermediateField ℚ ℂ) m := by
  intro n p hn hp hnm hpn S y hy
  exact FieldAxes.sum_coprime S (c := 1) (inf_le_left.trans bot_le) hn hp
    (one_dvd _) hnm hpn y hy

/-- A distinct row over the trivial group is empty or a singleton. -/
theorem at_one (hs : On 1 s) (hd : Distinct s) :
    s = 0 ∨ ∃ z : ℤ, s = {(z, 1)} := by
  by_cases h : s = 0
  · exact Or.inl h
  obtain ⟨⟨b, x⟩, hx⟩ := Multiset.exists_mem_of_ne_zero h
  have he : x = 1 := by simpa using hs (b, x) hx
  subst x
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have ht : t = 0 := by
    by_contra hn
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hn
    have hu' : u.2 = 1 := by simpa using hs u (Multiset.mem_cons_of_mem hu)
    rw [Distinct, Multiset.map_cons, Multiset.nodup_cons] at hd
    exact hd.1 (Multiset.mem_map.mpr ⟨u, hu, hu'⟩)
  subst t
  exact Or.inr ⟨b, rfl⟩

end Unity.HeightUpper.Scalar
end
