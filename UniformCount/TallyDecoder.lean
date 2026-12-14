import UniformCount.TallyConditional
import UniformCount.FiniteEntropyCode

/-!
# Coding the residual bits of a level

The first mask indicates the representatives that must be read. We allow
a further N bits for the common zero blocks. The recovery condition can use
the visible information, quotient, both masks and the transmitted bits.
Nothing is assumed about the dependence among these messages.
-/

noncomputable section
namespace UniformCount.Tally

open scoped Classical

variable {Ω α β γ ι κ : Type} [Fintype ι] {N : ℕ}

private def selected (x : ι → Bool) : Finset ι := Finset.univ.filter fun i => x i = true

private def residual (x : ι → Bool) (zero : Fin N → Bool) (rep : ι → Bool) :
    (Fin N → Bool) × (ι → Bool) := (zero, fun i => if x i then rep i else false)

private def supports (N : ℕ) (x : ι → Bool) : Finset ((Fin N → Bool) × (ι → Bool)) :=
  Finset.univ.image fun v : (Fin N → Bool) × (↥(selected x) → Bool) =>
    (v.1, fun i => if hi : i ∈ selected x then v.2 ⟨i, hi⟩ else false)

private lemma residual_mem (x : ι → Bool) (zero : Fin N → Bool) (rep : ι → Bool) :
    residual x zero rep ∈ supports N x := by
  refine Finset.mem_image.mpr ⟨(zero, fun i => rep i.val), Finset.mem_univ _, ?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  by_cases hi : x i = true <;> simp [selected, residual, hi]

private lemma support_card (N : ℕ) (x : ι → Bool) :
    (supports N x).card ≤ 2 ^ (N + (selected x).card) := by
  unfold supports
  refine Finset.card_image_le.trans ?_
  simp [pow_add]

lemma bitLog_two_pow (n : ℕ) : bitLog (2 ^ n) = (n : ℝ) := by
  unfold bitLog
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- The deterministic decoding implication. The representative bits at
indices outside the first mask are irrelevant. -/
def Decodes (s : Finset Ω) (W : Ω → α) (z : Ω → β) (q : Ω → γ)
    (x : Ω → ι → Bool) (y : Ω → κ → Bool)
    (zero : Ω → Fin N → Bool) (rep : Ω → ι → Bool) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, z u = z v → q u = q v → x u = x v → y u = y v →
    zero u = zero v → (∀ i, x u i = true → rep u i = rep v i) → W u = W v

private theorem residual_entropy {s : Finset Ω} (hs : s.Nonempty)
    {W : Ω → α} {z : Ω → β} {q : Ω → γ}
    {x : Ω → ι → Bool} {y : Ω → κ → Bool}
    {zero : Ω → Fin N → Bool} {rep : Ω → ι → Bool}
    (hdec : Decodes s W z q x y zero rep) :
    UniformCount.cond s W (fun w => ((q w, x w, y w), z w)) ≤
      (N : ℝ) + mean s (fun w => ones (x w)) := by
  let extra := fun w => residual (x w) (zero w) (rep w)
  let t := fun w => supports N (x w)
  calc
    _ ≤ mean s (fun w => bitLog (t w).card) := by
      apply cond_le_mean_bitLog_of_decodes extra t
      · intro u hu v hv hz he
        simp only [Prod.mk.injEq] at hz
        rcases hz with ⟨⟨hq, hx, hy⟩, hz⟩
        have he₀ : zero u = zero v := congrArg Prod.fst he
        apply hdec u hu v hv hz hq hx hy he₀
        intro i hi
        have he₁ := congrFun (congrArg Prod.snd he) i
        simpa [extra, residual, ← hx, hi] using he₁
      · intro w hw v hv hz
        simp only [Prod.mk.injEq] at hz
        have hx : x v = x w := hz.1.2.1
        unfold extra t
        rw [hx]
        exact residual_mem _ _ _
    _ ≤ mean s (fun w => (N : ℝ) + ones (x w)) := by
      apply mean_mono
      intro w _
      refine (bitLog_mono (support_card N (x w))).trans ?_
      rw [bitLog_two_pow, Nat.cast_add, ones_eq_card]
      exact le_rfl
    _ = _ := by rw [mean_add, mean_const hs]

/-- From the deterministic reconstruction of W to its conditional bit cost. -/
theorem decoder_bound {s : Finset Ω} (hs : s.Nonempty)
    {W : Ω → α} {z : Ω → β} {q : Ω → γ}
    {x : Ω → ι → Bool} {y : Ω → κ → Bool}
    {zero : Ω → Fin N → Bool} {rep : Ω → ι → Bool}
    (hdec : Decodes s W z q x y zero rep) :
    UniformCount.cond s W z ≤ (N : ℝ) + UniformCount.cond s q z +
      mean s (fun w => ones (x w)) + UniformCount.cond s x z + UniformCount.cond s y z := by
  let msg := fun w => (q w, x w, y w)
  have hle : UniformCount.cond s W z ≤ UniformCount.cond s (fun w => (W w, msg w)) z :=
    cond_le_of_factors fun _ _ _ _ h => congrArg Prod.fst h
  rw [cond_chain] at hle
  have hm : UniformCount.cond s msg z ≤
      UniformCount.cond s q z + (UniformCount.cond s x z + UniformCount.cond s y z) :=
    (cond_pair_le_add s q (fun w => (x w, y w)) z).trans
      (add_le_add le_rfl (cond_pair_le_add s x y z))
  unfold msg at hle hm
  linarith only [hle, hm, residual_entropy hs hdec]

/-- With a decoder, only the quotient entropy and the expected sizes of
the two masks remain to be estimated. -/
theorem decoded_step [Fintype κ] {j : ℕ} {s : Finset Ω} (hs : s.Nonempty)
    {W : Ω → α} {z : Ω → β} {q : Ω → γ}
    {x : Ω → ι → Bool} {y : Ω → κ → Bool}
    {zero : Ω → Fin N → Bool} {rep : Ω → ι → Bool}
    (hdec : Decodes s W z q x y zero rep)
    {d h K e Q : ℝ}
    (hx : (Fintype.card ι : ℝ) ≤ d) (hy : (Fintype.card κ : ℝ) ≤ d)
    (hW : (N : ℝ) + d * h = UniformCount.cond s W z)
    (hq : UniformCount.cond s q z ≤ 180 * K)
    (hm₁ : mean s (fun u => ones (x u)) ≤ 7600 * e)
    (hm₂ : mean s (fun u => ones (y u)) ≤ 3300 * K + Q / (2 : ℝ)^j * d) :
    d * h ≤ 180 * K + 7600 * e +
      (4 + η * j) * (7600 * e + 3300 * K + Q / (2 : ℝ)^j * d) + 4 * maskProb j * d := by
  refine cond_mask_step s x y z z hx hy hm₁ hm₂ ?_
  linarith only [decoder_bound hs hdec, hW, hq]

end UniformCount.Tally
