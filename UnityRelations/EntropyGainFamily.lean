module

public import UnityRelations.EntropyGainConditional
public import UnityRelations.RectangleEntropy

/-! The entropy polymatroid of actual functions on a finite probability
space. A finite set of functions is observed through its tuple of values. -/

@[expose] public section

noncomputable section

open Finset

namespace Unity.EntropyGain

variable {Ω G : Type*} {S : Finset Ω} {p : Ω → ℝ}

def readout (I : Finset (Ω → G)) (x : Ω) (i : I) : G := i.val x

theorem readout_iff {I : Finset (Ω → G)} {x y : Ω} :
    readout I x = readout I y ↔ ∀ f ∈ I, f x = f y :=
  ⟨fun h f hf => congrFun h ⟨f, hf⟩, fun he => funext fun f => he f.val f.property⟩

variable [DecidableEq (Ω → G)]

omit [DecidableEq (Ω → G)] in
@[simp] theorem readout_singleton {X : Ω → G} {x y : Ω} :
    readout {X} x = readout {X} y ↔ X x = X y := by
  rw [readout_iff]
  simp

@[simp] theorem readout_union {I J : Finset (Ω → G)} {x y : Ω} :
    readout (I ∪ J) x = readout (I ∪ J) y ↔
      readout I x = readout I y ∧ readout J x = readout J y := by
  rw [readout_iff, readout_iff, readout_iff]
  exact ⟨fun a => ⟨fun f hf => a f (mem_union_left _ hf), fun f hf => a f (mem_union_right _ hf)⟩,
    fun a f hf => (mem_union.mp hf).elim (a.1 f) (a.2 f)⟩

def family (G : Type*) [DecidableEq (Ω → G)] (h : Law S p) :
    RectangleEntropy.Entropy (Ω → G) where
  val I := obs S p (readout I)
  empty := obs_constant h fun _ _ _ _ => readout_iff.mpr (by simp)
  mono {_ _} sub := obs_mono h fun _ _ _ _ he => readout_iff.mpr
    fun f hf => readout_iff.mp he f (sub hf)
  submod I J := by
    have hu : obs S p (readout (I ∪ J)) =
        obs S p (joint (readout I) (readout J)) :=
      obs_equiv h fun _ _ _ _ => by simp [joint]
    rw [hu]
    apply obs_common h
    · intro x _ y _ hx
      exact readout_iff.mpr fun f hf => readout_iff.mp hx f (mem_inter.mp hf).1
    · intro x _ y _ hy
      exact readout_iff.mpr fun f hf => readout_iff.mp hy f (mem_inter.mp hf).2

theorem family_knows (h : Law S p) {I J : Finset (Ω → G)}
    (imp : ∀ x ∈ S, ∀ y ∈ S, readout I x = readout I y → readout J x = readout J y) :
    (family G h).Knows I J := by
  change obs S p (readout (I ∪ J)) = obs S p (readout I)
  refine obs_equiv h fun x hx y hy => ?_
  rw [readout_union]
  exact ⟨And.left, fun he => ⟨he, imp x hx y hy he⟩⟩

theorem family_one (h : Law S p) (X : Ω → G) :
    family G h {X} = obs S p X :=
  obs_equiv (X := readout {X}) h fun _ _ _ _ => readout_singleton

theorem family_two (h : Law S p) (X Y : Ω → G) :
    family G h ({X} ∪ {Y}) = obs S p (joint X Y) := by
  change obs S p (readout ({X} ∪ {Y})) = _
  exact obs_equiv h fun _ _ _ _ => by simp only [readout_union, readout_singleton, joint,
    Prod.mk.injEq]

theorem family_three (h : Law S p) (X Y Z : Ω → G) :
    family G h ({X} ∪ ({Y} ∪ {Z})) = obs S p (joint X (joint Y Z)) := by
  change obs S p (readout ({X} ∪ ({Y} ∪ {Z}))) = _
  exact obs_equiv h fun _ _ _ _ => by simp only [readout_union, readout_singleton, joint,
    Prod.mk.injEq]

theorem family_four (h : Law S p) (X Y Z W : Ω → G) :
    family G h (({X} ∪ {Y}) ∪ ({Z} ∪ {W})) = obs S p (joint (joint X Y) (joint Z W)) := by
  change obs S p (readout (({X} ∪ {Y}) ∪ ({Z} ∪ {W}))) = _
  exact obs_equiv h fun _ _ _ _ => by simp only [readout_union, readout_singleton, joint,
    Prod.mk.injEq]

end Unity.EntropyGain
