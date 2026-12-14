module

public import UnityRelations.SmallRowsCheck

@[expose] public section
noncomputable section
namespace Unity.Marked.Small

open Unity.Words Polynomial

/-! Both row tables, with exponents relative to a primitive thirtieth
root. Their second entries record the witness subwords used by the
blocked-family calculation. -/

def A : ℚ[X] := X + X ^ 2

def H₁ : ℚ[X] := A ^ 2 + A ^ 3 + 2 * (A ^ 2 - X ^ 4) * (A ^ 3 - X ^ 6)

def B₁ : ℚ[X] := A ^ 2 + 4 * X ^ 3 * (A ^ 3 - X ^ 6)

def H₂ : ℚ[X] := A ^ 2 + 2 * A ^ 4

def B₂ : ℚ[X] := A ^ 2 + 2 * X ^ 2 * A ^ 3

def masses (rs : List Entry) : ℚ[X] :=
  (rs.map ((fun n : ℕ => (X : ℚ[X]) ^ n) ∘ (fun r : Entry => r.1.length))).sum

def restricted (rs : List Entry) : List Entry := rs.filter (fun r => !r.2.isEmpty)

def rows₁ : List Entry := [
    ([0, 6], [0]),
    ([0, 1, 11], [0]),
    ([5, 6, 25], [5, 25]),
    ([3, 9, 27], []),
    ([1, 5, 11, 25], [5, 25]),
    ([3, 4, 14, 27], []),
    ([8, 9, 27, 28], []),
    ([2, 3, 9, 22], []),
    ([4, 8, 14, 27, 28], []),
    ([2, 3, 4, 14, 22], []),
    ([2, 8, 9, 22, 28], []),
    ([4, 5, 11, 22, 28], []),
    ([1, 2, 8, 14, 25], []),
    ([4, 5, 6, 16, 22, 28], [4, 5, 16, 22, 28]),
    ([0, 4, 10, 11, 22, 28], [0]),
    ([2, 6, 8, 14, 25, 26], [2, 8, 14, 25, 26]),
    ([0, 1, 2, 8, 14, 20], [0]),
    ([2, 4, 8, 14, 22, 28], []),
    ([5, 9, 11, 22, 28, 29], []),
    ([3, 4, 5, 11, 22, 23], []),
    ([4, 5, 11, 17, 27, 28], []),
    ([1, 2, 8, 9, 19, 25], []),
    ([1, 2, 3, 13, 14, 25], []),
    ([1, 7, 8, 14, 25, 27], []),
    ([5, 6, 9, 16, 22, 28, 29], [5, 9, 16, 22, 28, 29]),
    ([3, 4, 5, 6, 16, 22, 23], [3, 4, 5, 16, 22, 23]),
    ([4, 5, 6, 16, 17, 27, 28], [4, 5, 16, 17, 27, 28]),
    ([0, 9, 10, 11, 22, 28, 29], [0]),
    ([0, 3, 4, 10, 11, 22, 23], [0]),
    ([0, 4, 10, 11, 17, 27, 28], [0]),
    ([2, 6, 8, 9, 19, 25, 26], [2, 8, 9, 19, 25, 26]),
    ([2, 3, 6, 13, 14, 25, 26], [2, 3, 13, 14, 25, 26]),
    ([6, 7, 8, 14, 25, 26, 27], [7, 8, 14, 25, 26, 27]),
    ([0, 1, 2, 8, 9, 19, 20], [0]),
    ([0, 1, 2, 3, 13, 14, 20], [0]),
    ([0, 1, 7, 8, 14, 20, 27], [0]),
    ([3, 5, 9, 11, 22, 23, 29], []),
    ([5, 9, 11, 17, 27, 28, 29], []),
    ([3, 4, 5, 11, 17, 23, 27], []),
    ([1, 2, 3, 9, 13, 19, 25], []),
    ([1, 7, 8, 9, 19, 25, 27], []),
    ([1, 3, 7, 13, 14, 25, 27], []),
    ([3, 5, 6, 9, 16, 22, 23, 29], [3, 5, 9, 16, 22, 23, 29]),
    ([5, 6, 9, 16, 17, 27, 28, 29], [5, 9, 16, 17, 27, 28, 29]),
    ([3, 4, 5, 6, 16, 17, 23, 27], [3, 4, 5, 16, 17, 23, 27]),
    ([0, 3, 9, 10, 11, 22, 23, 29], [0]),
    ([0, 9, 10, 11, 17, 27, 28, 29], [0]),
    ([0, 3, 4, 10, 11, 17, 23, 27], [0]),
    ([2, 3, 6, 9, 13, 19, 25, 26], [2, 3, 9, 13, 19, 25, 26]),
    ([6, 7, 8, 9, 19, 25, 26, 27], [7, 8, 9, 19, 25, 26, 27]),
    ([3, 6, 7, 13, 14, 25, 26, 27], [3, 7, 13, 14, 25, 26, 27]),
    ([0, 1, 2, 3, 9, 13, 19, 20], [0]),
    ([0, 1, 7, 8, 9, 19, 20, 27], [0]),
    ([0, 1, 3, 7, 13, 14, 20, 27], [0])]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem rows₁_valid : ∀ r ∈ rows₁, Valid 6 r := by
  decide +kernel

theorem rows₁_nodup : (rows₁.map Prod.fst).Nodup := by
  decide +kernel

theorem rows₁_pair : ([0, 6], [0]) ∈ rows₁ := by
  exact List.mem_cons_self

theorem rows₁_mass : masses rows₁ = H₁ := by
  have hc : (rows₁.map fun r => r.1.length) =
      [2,3,3,3,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8] := by rfl
  unfold masses H₁ A
  rw [← List.map_map (g := fun n => (X : ℚ[X]) ^ n) (f := fun r : Entry => r.1.length), hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem rows₁_blocked : masses (restricted rows₁) = B₁ := by
  have hc : ((restricted rows₁).map fun r => r.1.length) =
      [2,3,3,4,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8] := by rfl
  unfold masses B₁ A
  rw [← List.map_map (g := fun n => (X : ℚ[X]) ^ n) (f := fun r : Entry => r.1.length), hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

def rows₂ : List Entry := [
    ([0, 1], [0]),
    ([0, 6, 26], [0]),
    ([1, 5, 25], [5, 25]),
    ([5, 6, 25, 26], [5, 25]),
    ([3, 9, 26, 27], []),
    ([4, 5, 22, 28], []),
    ([1, 3, 9, 21, 27], [3, 9, 21, 27]),
    ([0, 4, 10, 22, 28], [0]),
    ([3, 4, 14, 26, 27], []),
    ([8, 9, 26, 27, 28], []),
    ([2, 3, 9, 22, 26], []),
    ([5, 9, 22, 28, 29], []),
    ([3, 4, 5, 22, 23], []),
    ([4, 5, 17, 27, 28], []),
    ([1, 3, 4, 14, 21, 27], [3, 4, 14, 21, 27]),
    ([1, 8, 9, 21, 27, 28], [8, 9, 21, 27, 28]),
    ([1, 2, 3, 9, 21, 22], [2, 3, 9, 21, 22]),
    ([0, 9, 10, 22, 28, 29], [0]),
    ([0, 3, 4, 10, 22, 23], [0]),
    ([0, 4, 10, 17, 27, 28], [0]),
    ([4, 8, 14, 26, 27, 28], []),
    ([2, 3, 4, 14, 22, 26], []),
    ([2, 8, 9, 22, 26, 28], []),
    ([3, 5, 9, 22, 23, 29], []),
    ([5, 9, 17, 27, 28, 29], []),
    ([3, 4, 5, 17, 23, 27], []),
    ([1, 4, 8, 14, 21, 27, 28], [4, 8, 14, 21, 27, 28]),
    ([1, 2, 3, 4, 14, 21, 22], [2, 3, 4, 14, 21, 22]),
    ([1, 2, 8, 9, 21, 22, 28], [2, 8, 9, 21, 22, 28]),
    ([0, 3, 9, 10, 22, 23, 29], [0]),
    ([0, 9, 10, 17, 27, 28, 29], [0]),
    ([0, 3, 4, 10, 17, 23, 27], [0]),
    ([2, 4, 8, 14, 22, 26, 28], []),
    ([3, 5, 9, 17, 23, 27, 29], []),
    ([1, 2, 4, 8, 14, 21, 22, 28], [2, 4, 8, 14, 21, 22, 28]),
    ([0, 3, 9, 10, 17, 23, 27, 29], [0])]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem rows₂_valid : ∀ r ∈ rows₂, Valid 1 r := by
  decide +kernel

theorem rows₂_nodup : (rows₂.map Prod.fst).Nodup := by
  decide +kernel

theorem rows₂_pair : ([0, 1], [0]) ∈ rows₂ := by
  exact List.mem_cons_self

theorem rows₂_mass : masses rows₂ = H₂ := by
  have hc : (rows₂.map fun r => r.1.length) =
      [2,3,3,4,4,4,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,8,8] := by rfl
  unfold masses H₂ A
  rw [← List.map_map (g := fun n => (X : ℚ[X]) ^ n) (f := fun r : Entry => r.1.length), hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem rows₂_blocked : masses (restricted rows₂) = B₂ := by
  have hc : ((restricted rows₂).map fun r => r.1.length) =
      [2,3,3,4,5,5,6,6,6,6,6,6,7,7,7,7,7,7,8,8] := by rfl
  unfold masses B₂ A
  rw [← List.map_map (g := fun n => (X : ℚ[X]) ^ n) (f := fun r : Entry => r.1.length), hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

end Unity.Marked.Small
end
