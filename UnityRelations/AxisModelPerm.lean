module

public import UnityRelations.AxisModelDefs

@[expose] public section

noncomputable section
namespace Unity.Correlation.Model

open Unity.HeavyRows Unity.MomentInsertion
open scoped Classical

variable (M : Model)

/-! Isomorphisms track both the labels of the independent multiplicities
and the coordinates of their signed sum. -/

structure Iso (M N : Model) where
  labels : M.ι ≃ N.ι
  coords : M.G ≃+ N.G
  maps : ∀ i, coords (M.a i) = N.a (labels i)
  same : ∀ i, N.t (labels i) = M.t i

namespace Iso

variable {M N K : Model}

def refl (M : Model) : Iso M M :=
  ⟨Equiv.refl _, AddEquiv.refl _, fun _ => rfl, fun _ => rfl⟩

def trans (e : Iso M N) (g : Iso N K) : Iso M K where
  labels := e.labels.trans g.labels
  coords := e.coords.trans g.coords
  maps i := by
    change g.coords (e.coords (M.a i)) = K.a (g.labels (e.labels i))
    rw [e.maps, g.maps]
  same i := (g.same _).trans (e.same i)

def step (e : Iso M N) (d : ℕ) : Iso (M.step d) (N.step d) where
  labels := Equiv.prodCongr (Equiv.refl (Fin (d + 1))) e.labels
  coords := AddEquiv.piCongrRight (fun _ : Fin d => e.coords)
  maps ij := by
    funext k
    change e.coords (axis M.a d ij k) = axis N.a d (ij.1, e.labels ij.2) k
    simp only [axis, map_sub, apply_ite e.coords, map_zero, e.maps]
  same ij := e.same ij.2

def swapLabels (d r : ℕ) (ι : Type) :
    (Fin (r + 1) × Fin (d + 1) × ι) ≃ (Fin (d + 1) × Fin (r + 1) × ι) where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swapCoords (d r : ℕ) (G : Type) [AddCommGroup G] :
    (Fin r → Fin d → G) ≃+ (Fin d → Fin r → G) where
  toFun x i j := x j i
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Two successive axes commute by transposing both rectangles. -/
def swap (M : Model) (d r : ℕ) : Iso ((M.step d).step r) ((M.step r).step d) where
  labels := swapLabels d r M.ι
  coords := swapCoords d r M.G
  maps ij := by
    funext k l
    change axis (axis M.a d) r ij l k =
      axis (axis M.a r) d (ij.2.1, ij.1, ij.2.2) k l
    simp only [axis, Pi.sub_apply, ite_apply, Pi.zero_apply]
    split_ifs <;> simp
  same _ := rfl

def configs (e : Iso M N) : Config M.ι ≃ Config N.ι :=
  Equiv.arrowCongr e.labels (Equiv.refl _)

theorem configs_apply (e : Iso M N) (u : Config M.ι) (i : M.ι) :
    e.configs u (e.labels i) = u i := by
  simp [configs]

theorem value_eq (e : Iso M N) (u : Config M.ι) :
    value N.a (e.configs u) = e.coords (value M.a u) := by
  unfold value
  rw [← e.labels.sum_comp, map_sum]
  simp only [e.configs_apply, map_zsmul, e.maps]

theorem weight_eq (e : Iso M N) (u : Config M.ι) :
    weight N.t (e.configs u) = weight M.t u := by
  unfold weight
  rw [← e.labels.prod_comp]
  simp only [e.configs_apply, e.same]

theorem F_eq (e : Iso M N) (x : M.G) :
    F M.a M.t x = F N.a N.t (e.coords x) := by
  unfold F
  rw [← e.configs.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [e.value_eq, e.weight_eq]
  by_cases hx : value M.a u = x
  · simp [hx]
  · simp [hx, e.coords.injective.ne hx]

theorem F_zero_eq (e : Iso M N) : F M.a M.t 0 = F N.a N.t 0 := by
  simpa using e.F_eq 0

theorem f_eq (e : Iso M N) (x : M.G) : M.f x = N.f (e.coords x) := by
  unfold Model.f Correlation.f
  rw [e.F_eq x, e.F_zero_eq]

theorem range_eq (e : Iso M N) :
    Set.range (fun x : {x : M.G // x ≠ 0} => M.f x.val) =
      Set.range (fun x : {x : N.G // x ≠ 0} => N.f x.val) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨e.coords x.val, e.coords.map_ne_zero_iff.mpr x.property⟩, (e.f_eq _).symm⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨x, rfl⟩ := e.coords.surjective y
    exact ⟨⟨x, e.coords.map_ne_zero_iff.mp hy⟩, e.f_eq x⟩

end Iso

theorem run_iso {B C : List ℕ} (e : B.Perm C) : Nonempty (Iso (M.run B) (M.run C)) := by
  induction e with
  | nil => exact ⟨Iso.refl _⟩
  | cons p _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.step (p - 1)⟩
  | swap p q B => exact ⟨Iso.swap (M.run B) (p - 1) (q - 1)⟩
  | trans _ _ ih ig =>
    obtain ⟨e⟩ := ih
    obtain ⟨g⟩ := ig
    exact ⟨e.trans g⟩

theorem zeroMass_reorder {B C : List ℕ} (e : B.Perm C) : M.zeroMass B = M.zeroMass C := by
  obtain ⟨s⟩ := M.run_iso e
  simp only [zeroMass, e.mem_iff, s.F_zero_eq]

theorem peakValue_reorder {B C : List ℕ} (e : B.Perm C) :
    M.peakValue B = M.peakValue C := by
  obtain ⟨s⟩ := M.run_iso e
  rw [peakValue, peakValue, s.range_eq]

end Unity.Correlation.Model
end
