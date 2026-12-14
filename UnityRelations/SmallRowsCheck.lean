module

public import UnityRelations.SmallRowsBasis

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

/-! A short certificate for each row. A positive witness for a sum of
one is a sublist. For negative tests, a single integral linear form
suffices whenever it separates the candidate subset sums. -/

open Coord

def tag (u : Coord) : ℤ :=
  u.a + 32 * (u.b + 32 * (u.c + 32 * (u.d + 32 * (u.e +
    32 * (u.f + 32 * (u.g + 32 * u.h))))))

def vector : List ℕ → Coord
  | [] => zero
  | x :: xs => add (power x) (vector xs)

def labels (xs : List ℕ) : List ℤ := xs.map (fun x => tag (power x))

def word (z : ℂ) (xs : List ℕ) : Multiset ℂ := ↑(xs.map (fun n => z ^ n))

theorem tag_vector (xs : List ℕ) : tag (vector xs) = (labels xs).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change tag (add (power x) (vector xs)) = (tag (power x) :: labels xs).sum
    rw [List.sum_cons, ← ih]
    simp only [tag, add]
    ring

theorem word_sum {z : ℂ} (hz : IsPrimitiveRoot z 30) {xs : List ℕ}
    (hb : ∀ x ∈ xs, x < 30) : (word z xs).sum = Coord.ev z (vector xs) := by
  induction xs with
  | nil => simp [word, vector, ev_zero]
  | cons x xs ih =>
    change (z ^ x ::ₘ word z xs).sum = Coord.ev z (add (power x) (vector xs))
    rw [Multiset.sum_cons, ev_add, ev_power hz (hb _ (by simp)),
      ih (fun y hy => hb y (by simp [hy]))]

private theorem subword (z : ℂ) {s : Multiset ℂ} {xs : List ℕ} (hs : s ≤ word z xs) :
    ∃ ys, List.Sublist ys xs ∧ s = word z ys := by
  induction xs generalizing s with
  | nil =>
    have : s = 0 := by simpa [word] using hs
    exact ⟨[], .slnil, this⟩
  | cons x xs ih =>
    change s ≤ z ^ x ::ₘ word z xs at hs
    by_cases hm : z ^ x ∈ s
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hm
      obtain ⟨ys, hy, rfl⟩ := ih ((Multiset.cons_le_cons_iff _).mp hs)
      exact ⟨x :: ys, hy.cons_cons _, rfl⟩
    · obtain ⟨ys, hy, h⟩ := ih ((Multiset.le_cons_of_notMem hm).mp hs)
      exact ⟨ys, hy.cons _, h⟩

def avoid : List ℤ → ℤ → Bool
  | [], k => k != 0
  | x :: xs, k => avoid xs k && avoid xs (k - x)

def clean : List ℤ → Bool
  | [] => true
  | x :: xs => clean xs && avoid xs (-x)

theorem avoid_sound {xs ys : List ℤ} {k : ℤ} (ha : avoid xs k = true)
    (hs : ys.Sublist xs) : ys.sum ≠ k := by
  induction xs generalizing k ys with
  | nil =>
    simp only [List.sublist_nil] at hs
    subst ys
    simpa [avoid, ne_comm] using ha
  | cons x xs ih =>
    rw [avoid, Bool.and_eq_true] at ha
    rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, hr⟩
    · exact ih ha.1 h
    · rw [List.sum_cons]
      have := ih ha.2 hr
      omega

theorem clean_sound {xs ys : List ℤ} (hc : clean xs = true) (hs : ys.Sublist xs)
    (hn : ys ≠ []) : ys.sum ≠ 0 := by
  induction xs generalizing ys with
  | nil => exact (hn (List.sublist_nil.mp hs)).elim
  | cons x xs ih =>
    rw [clean, Bool.and_eq_true] at hc
    rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, hr⟩
    · exact ih hc.1 h hn
    · rw [List.sum_cons]
      have := avoid_sound hc.2 hr
      omega

abbrev Entry := List ℕ × List ℕ

/-- The second list is empty exactly for rows with no subword of sum one. -/
abbrev Valid (b : ℕ) (r : Entry) : Prop :=
  r.1.Pairwise (· < ·) ∧
  (∀ x ∈ r.1, x < 30) ∧
  vector r.1 = add (power 0) (power b) ∧
  clean (labels r.1) = true ∧
  (if r.2 = [] then avoid (labels r.1) 1 = true
   else r.2.Sublist r.1 ∧ vector r.2 = power 0)

variable {z : ℂ} {b : ℕ} {r s : Entry}

theorem valid_good (hz : IsPrimitiveRoot z 30) (hb : b < 30) (hr : Valid b r) :
    OnRoots 30 (word z r.1) ∧ Free (word z r.1) ∧ (word z r.1).sum = 1 + z ^ b ∧
    (word z r.1).Nodup := by
  obtain ⟨hord, hbd, hs, hc, -⟩ := hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hw)
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  · intro a ha hn hsum
    obtain ⟨xs, hx, rfl⟩ := subword z ha
    rw [word_sum hz (fun n h => hbd n (hx.subset h)), ← ev_zero z] at hsum
    have h0 := ev_injective hz hsum
    have h1 : labels xs ≠ [] := by
      simpa [word, labels] using hn
    apply clean_sound hc (hx.map _) h1
    change (labels xs).sum = 0
    rw [← tag_vector, h0]
    rfl
  · rw [word_sum hz hbd, hs, ev_add, ev_power hz (by decide : 0 < 30),
      ev_power hz hb, pow_zero]
  · exact Multiset.coe_nodup.mpr
      (hord.nodup.map_on (fun _ hi _ hj h => hz.pow_inj (hbd _ hi) (hbd _ hj) h))

theorem valid_hasOne (hz : IsPrimitiveRoot z 30) (hr : Valid b r) :
    hasOne (word z r.1) ↔ r.2 ≠ [] := by
  obtain ⟨-, hbd, -, -, hc⟩ := hr
  split at hc
  next h =>
    simp only [h, ne_eq, not_true_eq_false, iff_false]
    rintro ⟨a, ha, hsum⟩
    obtain ⟨xs, hx, rfl⟩ := subword z ha
    have he : Coord.ev z (power 0) = 1 := by rw [ev_power hz (by decide), pow_zero]
    rw [word_sum hz (fun n m => hbd n (hx.subset m)), ← he] at hsum
    apply avoid_sound hc (hx.map _)
    change (labels xs).sum = 1
    rw [← tag_vector, ev_injective hz hsum]
    rfl
  next h =>
    refine ⟨fun _ => h, fun _ => ⟨word z r.2, Multiset.coe_le.mpr (hc.1.map _).subperm, ?_⟩⟩
    rw [word_sum hz (fun n m => hbd n (hc.1.subset m)), hc.2,
      ev_power hz (by decide), pow_zero]

theorem valid_inj (hz : IsPrimitiveRoot z 30) (hr : Valid b r) (hs : Valid b s)
    (he : word z r.1 = word z s.1) : r.1 = s.1 := by
  have hm (x : ℕ) (h : x ∈ r.1) : x ∈ s.1 := by
    have h' : z ^ x ∈ word z s.1 := by
      rw [← he]
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨x, h, rfl⟩)
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp (Multiset.mem_coe.mp h')
    exact (hz.pow_inj (hs.2.1 _ hy) (hr.2.1 _ h) heq) ▸ hy
  have hn (x : ℕ) (h : x ∈ s.1) : x ∈ r.1 := by
    have h' : z ^ x ∈ word z r.1 := by
      rw [he]
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨x, h, rfl⟩)
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp (Multiset.mem_coe.mp h')
    exact (hz.pow_inj (hr.2.1 _ hy) (hs.2.1 _ h) heq) ▸ hy
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (lt_asymm h k).elim) hr.1 hs.1
    ((List.perm_ext_iff_of_nodup hr.1.nodup hs.1.nodup).mpr fun x => ⟨hm x, hn x⟩)

end Unity.Marked.Small
end
