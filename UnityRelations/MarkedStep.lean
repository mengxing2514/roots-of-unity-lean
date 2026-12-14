module

public import UnityRelations.MarkedEncode
public import UnityRelations.MarkedFrame

@[expose] public section

/-! The ordinary marked splitting step and its exact polynomial. -/
noncomputable section
namespace Unity.Marked

open Unity.Words Polynomial
open scoped Classical

variable {n d : ℕ}

def start : Family 2 where
  words := {{1}}
  single := by simp
  good := by
    intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    refine ⟨by simp [OnRoots], ?_, by simp, Multiset.nodup_singleton _⟩
    intro t ht hne
    rcases Multiset.le_singleton.mp ht with hz | hz
    · exact (hne hz).elim
    · simp [hz]

theorem poly_start : poly start = X := by simp [poly, start, weight]

/-- Keep the unmarked roots in row zero and multiply the remaining rows
by the negative of the marked root. -/
def ordinaryWord (D : Frame n d) (c : Config d) : Multiset ℂ :=
  encode D c 1 (-c.1.2)

def ordinaryWords (D : Frame n d) (F : Family n) : Finset (Multiset ℂ) :=
  (ordinary F.words d).image (ordinaryWord D)

variable {F : Family n} {c : Config d}

theorem ordinary_valid (h : c ∈ ordinary F.words d) : Valid n 1 c :=
  valid_choices F.good (mem_ordinary.mp h).1

theorem ordinary_cut (h : c ∈ ordinary F.words d) : Cut c 1 (-c.1.2) := by
  have v := ordinary_valid h
  obtain ⟨j, hj⟩ := (mem_ordinary.mp h).2
  intro r hr t ht heq
  have hs := ht j
  rw [hj] at hs
  have he := heq j
  rcases Multiset.le_singleton.mp hs with hz | hz
  · simpa [hz] using he
  · have hrneg : r.sum = -c.1.2 := by simpa [hz] using he
    have hsub := (Multiset.cons_le_cons c.1.2 hr).trans (Multiset.cons_erase v.mark).le
    exact (v.head.2.1 _ hsub Multiset.cons_ne_zero (by
      rw [Multiset.sum_cons, hrneg, add_neg_cancel])).elim

theorem ordinary_pow (D : Frame n d) (h : c ∈ ordinary F.words d) :
    (-c.1.2) ^ n = 1 := (D.even.neg_pow _).trans (ordinary_valid h).mark_pow

theorem ordinary_good (D : Frame n d) (h : c ∈ ordinary F.words d) :
    OnRoots (n * (d + 1)) (ordinaryWord D c) ∧ Free (ordinaryWord D c) ∧
      (ordinaryWord D c).sum = 1 ∧ (ordinaryWord D c).Nodup :=
  encode_good D (ordinary_valid h) (one_pow _) (ordinary_pow D h)
    (by simp [sub_eq_add_neg]) (ordinary_cut h)

theorem ordinary_signature (D : Frame n d) (h : c ∈ ordinary F.words d) :
    signature D (ordinaryWord D c) = -c.1.2 :=
  (encode_signature D (ordinary_valid h) (one_pow _) (ordinary_pow D h)).trans (mul_one _)

theorem ordinary_inj (D : Frame n d) (F : Family n) :
    Set.InjOn (ordinaryWord D) (ordinary F.words d) := by
  intro c hc c' hc' he
  have h := congrArg (signature D) he
  rw [ordinary_signature D hc, ordinary_signature D hc'] at h
  have hu := neg_injective h
  apply encode_recover D (ordinary_valid hc) (ordinary_valid hc') (one_pow n) (ordinary_pow D hc) hu
  simpa only [ordinaryWord, hu] using he

theorem ordinary_normSq (D : Frame n d) {s : Multiset ℂ} (h : s ∈ ordinaryWords D F) :
    Complex.normSq (signature D s) = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
  rw [ordinary_signature D hc, Complex.normSq_neg, normSq_of_pow D.pos (ordinary_valid hc).mark_pow]

theorem ordinary_disjoint (D : Frame n d) (F : Family n) :
    Disjoint F.words (ordinaryWords D F) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  have h := ordinary_normSq D ht
  rw [signature_old D (F.good s hs).1, Complex.normSq_zero] at h
  exact zero_ne_one h

def expand (D : Frame n d) (F : Family n) : Family (n * (d + 1)) where
  words := F.words ∪ ordinaryWords D F
  single := Finset.mem_union_left _ F.single
  good := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨hr, hf, hsum, hnd⟩ := F.good s hs
      refine ⟨?_, hf, hsum, hnd⟩
      intro z hz
      rw [pow_mul, hr z hz, one_pow]
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      exact ordinary_good D hc

theorem poly_expand (D : Frame n d) (F : Family n) :
    poly (expand D F) = update (poly F) d := by
  have hw : weight (ordinaryWords D F) = ∑ c ∈ ordinary F.words d, score c :=
    weight_image (ordinary_inj D F) (fun c hc => encode_card D (ordinary_valid hc) 1 (-c.1.2))
  change weight (F.words ∪ ordinaryWords D F) = _
  rw [show weight (F.words ∪ ordinaryWords D F) = weight F.words + weight (ordinaryWords D F)
    from Finset.sum_union (ordinary_disjoint D F), hw, sum_ordinary]
  rfl

def step (F : Family n) (hn : 0 < n) (he : Even n) (hp : (d + 1).Prime)
    (hnd : ¬ (d + 1) ∣ n) : Family (n * (d + 1)) :=
  expand (frame hn he hp hnd) F

theorem poly_step (F : Family n) (hn : 0 < n) (he : Even n) (hp : (d + 1).Prime)
    (hnd : ¬ (d + 1) ∣ n) : poly (step F hn he hp hnd) = update (poly F) d :=
  poly_expand _ _

end Unity.Marked
end
