module

public import UnityRelations.SmallRowsData

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

/-! The two tables give six families as the primitive generator varies. -/

open scoped Classical

def render (z : ℂ) (r : Entry) : Multiset ℂ := word z r.1

def collection (z : ℂ) (rs : List Entry) :=
  (rs.map (render z)).toFinset

private theorem mass_collection {z : ℂ} {b : ℕ} {rs : List Entry}
    (hz : IsPrimitiveRoot z 30) (hv : ∀ r ∈ rs, Valid b r)
    (hn : (rs.map Prod.fst).Nodup) : weight (collection z rs) = masses rs := by
  have hno : (rs.map (render z)).Nodup := by
    refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hn)).mpr ?_
    intro r hr s hs he
    exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hn)).mp hn r hr s hs
      (valid_inj hz (hv r hr) (hv s hs) he)
  rw [weight, collection, List.sum_toFinset _ hno, List.map_map]
  simp [masses, Function.comp_def, render, word]

private theorem blocked_collection {z : ℂ} {b : ℕ} {rs : List Entry}
    (hz : IsPrimitiveRoot z 30) (hv : ∀ r ∈ rs, Valid b r) :
    blocked (collection z rs) = collection z (restricted rs) := by
  ext s
  simp only [blocked, collection, restricted, Finset.mem_filter, List.mem_toFinset,
    List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hs⟩
    refine ⟨r, ⟨hr, ?_⟩, rfl⟩
    simpa using (valid_hasOne hz (hv r hr)).mp hs
  · rintro ⟨r, ⟨hr, hne⟩, rfl⟩
    exact ⟨⟨r, hr, rfl⟩, (valid_hasOne hz (hv r hr)).mpr (by simpa using hne)⟩

private theorem mass_blocked_collection {z : ℂ} {b : ℕ} {rs : List Entry}
    (hz : IsPrimitiveRoot z 30) (hv : ∀ r ∈ rs, Valid b r)
    (hn : (rs.map Prod.fst).Nodup) :
    weight (blocked (collection z rs)) = masses (restricted rs) := by
  rw [blocked_collection hz hv]
  exact mass_collection hz (fun r h => hv r (List.mem_filter.mp h).1)
    (hn.sublist (List.filter_sublist.map _))

def build {z : ℂ} {b : ℕ} {rs : List Entry}
    (hz : IsPrimitiveRoot z 30) (hb : b < 30) (hv : ∀ r ∈ rs, Valid b r)
    (hp : ([0, b], [0]) ∈ rs) : Extra 30 where
  β := 1 + z ^ b
  words := collection z rs
  good := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact valid_good hz hb (hv r hr)
  pair := word z [0, b]
  pair_mem := List.mem_toFinset.mpr (List.mem_map.mpr ⟨([0, b], [0]), hp, rfl⟩)
  pair_shape := by
    refine ⟨z ^ b, ?_⟩
    change (z ^ 0 ::ₘ z ^ b ::ₘ (0 : Multiset ℂ)) = _
    rw [pow_zero]
    rfl

def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (30 : ℂ))

private theorem hζ : IsPrimitiveRoot ζ 30 := by
  simpa [ζ] using Complex.isPrimitiveRoot_exp 30 (by decide)

def generator (i : Fin 6) : ℕ := ![1, 7, 1, 7, 13, 19] i

theorem gen_primitive (i : Fin 6) : IsPrimitiveRoot (ζ ^ generator i) 30 :=
  hζ.pow_of_coprime _ ((by decide : ∀ j : Fin 6, (generator j).Coprime 30) i)

/-- The first two families use the target 1 + z⁶, the last four use 1 + z. -/
def E (i : Fin 6) : Extra 30 :=
  if i.val < 2 then build (gen_primitive i) (by decide : 6 < 30) rows₁_valid rows₁_pair
  else build (gen_primitive i) (by decide : 1 < 30) rows₂_valid rows₂_pair

theorem weight_E (i : Fin 6) :
    weight (E i).words = if i.val < 2 then H₁ else H₂ := by
  unfold E
  split
  · exact (mass_collection (gen_primitive i) rows₁_valid rows₁_nodup).trans rows₁_mass
  · exact (mass_collection (gen_primitive i) rows₂_valid rows₂_nodup).trans rows₂_mass

theorem weight_blocked_E (i : Fin 6) :
    weight (blocked (E i).words) = if i.val < 2 then B₁ else B₂ := by
  unfold E
  split
  · exact (mass_blocked_collection (gen_primitive i) rows₁_valid rows₁_nodup).trans rows₁_blocked
  · exact (mass_blocked_collection (gen_primitive i) rows₂_valid rows₂_nodup).trans rows₂_blocked

def exponent (i : Fin 6) := generator i * (if i.val < 2 then 6 else 1)

private theorem beta_shape (i : Fin 6) : (E i).β = 1 + ζ ^ exponent i := by
  unfold E exponent
  split <;> simp only [build, pow_mul]

private theorem norm_mul (x : ℂ) (hx : x ^ 30 = 1) :
    (Complex.normSq (1 + x) : ℂ) * x = (1 + x) ^ 2 := by
  have hxx : x * (starRingEnd ℂ) x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hx
      (by decide), one_pow, Complex.ofReal_one]
  rw [← Complex.mul_conj, map_add, map_one]
  linear_combination (1 + x) * hxx

private theorem main_identity (i : Fin 6) :
    (Complex.normSq (E i).β : ℂ) * ζ ^ exponent i = (1 + ζ ^ exponent i) ^ 2 := by
  rw [beta_shape]
  exact norm_mul _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])

theorem hinj : Function.Injective (fun i => Complex.normSq (E i).β) := by
  intro i j he
  have hi := main_identity i
  change Complex.normSq (E i).β = Complex.normSq (E j).β at he
  rw [he] at hi
  have h : (ζ ^ exponent i - ζ ^ exponent j) * (ζ ^ exponent i * ζ ^ exponent j - 1) = 0 := by
    linear_combination -(ζ ^ exponent j) * hi + (ζ ^ exponent i) * main_identity j
  rcases mul_eq_zero.mp h with h | h
  · have hh := sub_eq_zero.mp h
    rw [(hζ.isOfFinOrder (by decide)).pow_inj_mod, ← hζ.eq_orderOf] at hh
    exact (by decide : ∀ a b : Fin 6, exponent a % 30 = exponent b % 30 → a = b) i j hh
  · rw [← pow_add, sub_eq_zero, hζ.pow_eq_one_iff_dvd] at h
    exact ((by decide : ∀ a b : Fin 6, ¬ 30 ∣ exponent a + exponent b) i j h).elim

theorem hne : ∀ i, Complex.normSq (E i).β ≠ 1 := by
  intro i he
  have hi := main_identity i
  rw [he, Complex.ofReal_one] at hi
  have h : (ζ ^ exponent i) ^ 3 = 1 := by
    linear_combination (1 - ζ ^ exponent i) * hi
  rw [← pow_mul, hζ.pow_eq_one_iff_dvd] at h
  exact (by decide : ∀ a : Fin 6, ¬ 30 ∣ exponent a * 3) i h

/-- Counting polynomial at the end of the construction through the prime 23. -/
def finalPoly : Polynomial ℚ :=
  let P := update (update X 2) 4
  let Q := update P 6 + 2 * bonus H₁ B₁ + 4 * bonus H₂ B₂
  update (update (update (update (update Q 10) 12) 16) 18) 22

end Unity.Marked.Small
end
