module

public import UnityRelations.MiddleScanState

/-! A transition retires one of the two matched parts and keeps the
shorter as the distinguished row of the next stage. -/

@[expose] public section

noncomputable section
namespace Unity.MiddleScan
open Finset Function
open scoped Classical

variable {p : ℕ} [NeZero p] {n : ℕ} {X : Fin p → Row}

theorem advance (S : Stage X n) (hn : n < p) : Nonempty (Stage X (n+1)) := by
  let j : Fin p := ⟨n,hn⟩
  have hj : j.val = n := rfl
  have hr : S.ref < j := S.ref_lt
  have hpos : 0 < j := lt_of_le_of_lt (Fin.zero_le _) hr
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.val_pos_iff.mpr hpos)
  obtain ⟨P,R,A,B,hx,hu,he,hok⟩ := match_rows (X j) (S.T S.ref)
  let A' := update S.A j A
  let B' := update S.B j B
  let e' := update S.e j S.ref
  let T' := update (update S.T S.ref R) j P
  have hA : A' j = A := update_self ..
  have hB : B' j = B := update_self ..
  have he' : e' j = S.ref := update_self ..
  have hP : T' j = P := update_self ..
  have hR : T' S.ref = R := by simp only [T',update_of_ne hr.ne,update_self]
  have hchoose : ∃ r : Fin p, r.val < n+1 ∧ value (T' r) = value R ∧
      (T' r).card ≤ P.card ∧ (T' r).card ≤ R.card := by
    rcases le_total P.card R.card with h | h
    · exact ⟨j,Nat.lt_succ_self n,by rw [hP,he],by rw [hP],by rw [hP]; exact h⟩
    · exact ⟨S.ref,Nat.lt_succ_of_lt S.ref_lt,by rw [hR],by rw [hR]; exact h,by rw [hR]⟩
  obtain ⟨r,hri,hval,hshortP,hshortR⟩ := hchoose
  obtain ⟨hA0,hB0,hT0⟩ := S.outside j (le_refl _)
  have hv : (∑ i, value (B' i)) = (∑ i, value (S.B i)) + value B := by
    rw [← hB]
    exact sum_new j (fun i h => by simp only [B',update_of_ne h]) (by rw [hB0,value_zero])
  have hcount : (∑ i, (B' i).card) = (∑ i, (S.B i).card) + B.card := by
    rw [← hB]
    exact sum_new j (fun i h => by simp only [B',update_of_ne h]) (by rw [hB0,Multiset.card_zero])
  have hcost : charge B' = charge S.B + (n-1)*B.card := by
    unfold charge
    rw [← hB]
    exact sum_new j (fun i h => by simp only [B',update_of_ne h])
      (by rw [hB0,Multiset.card_zero,mul_zero])
  have href := S.reference
  rw [hu,value_add] at href
  have hsize : (S.T S.ref).card = R.card + B.card := by rw [hu,Multiset.card_add]
  refine ⟨⟨A',B',T',e',r,hri,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [show A' 0 = S.A 0 from update_of_ne hpos.ne _ _,S.A_zero]
  · rw [show B' 0 = S.B 0 from update_of_ne hpos.ne _ _,S.B_zero]
  · intro i hi
    have hij : i ≠ j := by omega
    have hir : i ≠ S.ref := ne_of_gt (hr.trans (show j < i from hi))
    simp only [A',B',T',update_of_ne hij,update_of_ne hir]
    exact S.outside i (by omega)
  · intro i hi
    by_cases hij : i = j
    · subst i
      rw [he']
      exact hr
    · rw [show e' i = S.e i from update_of_ne hij _ _]
      exact S.earlier i hi
  · intro i
    have hstep : (∑ k, if e' k = i then B' k else 0) =
        (∑ k, if S.e k = i then S.B k else 0) + (if S.ref = i then B else 0) := by
      rw [← he',← hB]
      exact sum_new j (fun k h => by simp only [B',e',update_of_ne h]) (by simp [hB0])
    rw [hstep]
    have old := S.split i
    by_cases hij : i = j
    · subst i
      simp only [hj,lt_self_iff_false,ite_false,hA0,hT0,zero_add] at old
      rw [hP,hA,ite_eq_right hr.ne,← old,hj,ite_eq_left (Nat.lt_succ_self _),hx]
      simp
    rw [show A' i = S.A i from update_of_ne hij _ _]
    have hi : i.val < n+1 ↔ i.val < n := by omega
    rw [if_congr hi rfl rfl,old]
    by_cases hir : i = S.ref
    · subst i
      rw [hR,hu,ite_eq_left rfl]
      ac_rfl
    · simp only [T',update_of_ne hij,update_of_ne hir,ite_eq_right (Ne.symm hir),add_zero]
  · intro i
    by_cases hij : i = j
    · subst i
      rw [hA,hB]
      exact hok
    · simp only [A',B',update_of_ne hij]
      exact S.child_ok i
  · intro i hi
    have hprefix : (∑ k ∈ univ.filter (fun k => k < i), value (B' k)) =
        ∑ k ∈ univ.filter (fun k => k < i), value (S.B k) := by
      refine sum_congr rfl ?_
      intro k hk
      have hki := (mem_filter.mp hk).2
      have hkj : k ≠ j := by omega
      simp only [B',update_of_ne hkj]
    rw [hprefix]
    by_cases hij : i = j
    · subst i
      have hsum : (∑ k ∈ univ.filter (fun k => k < j), value (S.B k)) =
          ∑ k, value (S.B k) := by
        refine sum_subset (filter_subset _ _) ?_
        intro k hk hn
        have hge : n ≤ k.val := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hk,h⟩)
        rw [(S.outside k hge).2.1,value_zero]
      rw [hsum,hA,hB,value_child,hx,value_add,he,← href]
      abel
    · simp only [A',B',update_of_ne hij]
      exact S.difference i (by omega)
  · rw [hval,hv,← href]
    abel
  · rw [hcount]
    have := S.count
    omega
  · rw [hcost]
    exact budget_step hn1 S.budget hsize (size_change hr.ne.symm hT0 R P) hshortP hshortR

theorem finish (X : Fin p → Row) : Nonempty (Stage X p) := by
  suffices ∀ n : ℕ, 0 < n → n ≤ p → Nonempty (Stage X n) from
    this p (NeZero.pos p) le_rfl
  intro n hn hnp
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact start X
    obtain ⟨S⟩ := ih h (by omega)
    exact advance S hnp

end Unity.MiddleScan
end
