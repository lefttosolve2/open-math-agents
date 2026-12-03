import OMAStatements.S_mo_24049
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hs hn hsw hng hβ u hint a
  have hu : ∀ z : ℝ, u z + u (-z) = (1 - β) * z ^ 2 := by
    intro z
    simp only [u]
    rcases lt_trichotomy z 0 with h | h | h
    · rw [if_neg (by linarith), if_pos (by linarith)]; ring
    · subst h; simp
    · rw [if_pos h, if_neg (by linarith)]; ring
  have hZneg : ∀ c w, c * X (neg w) + (1 - c) * Y (neg w) = -(c * X w + (1 - c) * Y w) := by
    intro c w; rw [(hng w).1, (hng w).2]; ring
  have hint2 : ∀ c, Integrable (fun w => u (-(c * X w + (1 - c) * Y w))) μ := by
    intro c
    have := (hn.integrable_comp_emb neg.measurableEmbedding).mpr (hint c)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Function.comp, hZneg]
  have hA : ∀ c, ∫ w, u (c * X w + (1 - c) * Y w) ∂μ =
      (1 - β) / 2 * ∫ w, (c * X w + (1 - c) * Y w) ^ 2 ∂μ := by
    intro c
    have e1 : ∫ w, u (-(c * X w + (1 - c) * Y w)) ∂μ = ∫ w, u (c * X w + (1 - c) * Y w) ∂μ := by
      rw [← hn.integral_comp' (fun w => u (c * X w + (1 - c) * Y w))]
      simp only [hZneg]
    have e2 : ∫ w, (u (c * X w + (1 - c) * Y w) + u (-(c * X w + (1 - c) * Y w))) ∂μ =
        (1 - β) * ∫ w, (c * X w + (1 - c) * Y w) ^ 2 ∂μ := by
      rw [← integral_const_mul]
      simp only [hu]
    rw [integral_add (hint c) (hint2 c), e1] at e2
    linarith
  rw [hA a, hA (1 / 2)]
  rcases eq_or_lt_of_le hβ with h | h
  · subst h; simp
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  have hsq : ∀ c, Integrable (fun w => (c * X w + (1 - c) * Y w) ^ 2) μ := by
    intro c
    have := ((hint c).add (hint2 c)).const_mul (1 - β)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, hu]
    field_simp [show (1 - β) ≠ 0 by linarith]
  have h1 : (fun w => (1 * X w + (1 - 1) * Y w) ^ 2) = fun w => X w ^ 2 := by
    funext w; ring
  have h0 : (fun w => (0 * X w + (1 - 0) * Y w) ^ 2) = fun w => Y w ^ 2 := by
    funext w; ring
  have iX : Integrable (fun w => X w ^ 2) μ := h1 ▸ hsq 1
  have iY : Integrable (fun w => Y w ^ 2) μ := h0 ▸ hsq 0
  have iH := hsq (1 / 2)
  have hXY : ∫ w, X w ^ 2 ∂μ = ∫ w, Y w ^ 2 ∂μ := by
    rw [← hs.integral_comp' (fun w => X w ^ 2)]
    simp only [(hsw _).1]
  have iD : Integrable (fun w => (X w - Y w) ^ 2) μ := by
    have := ((iX.const_mul 2).add (iY.const_mul 2)).sub (iH.const_mul 4)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : (fun w => (a * X w + (1 - a) * Y w) ^ 2) = fun w =>
      (1 / 2 * X w + (1 - 1 / 2) * Y w) ^ 2 +
        ((a - 1 / 2) * (X w ^ 2 - Y w ^ 2) + (a - 1 / 2) ^ 2 * (X w - Y w) ^ 2) := by
    funext w; ring
  have iE : Integrable (fun w => (a - 1 / 2) * (X w ^ 2 - Y w ^ 2)) μ :=
    (iX.sub iY).const_mul _
  have iF : Integrable (fun w => (a - 1 / 2) ^ 2 * (X w - Y w) ^ 2) μ := iD.const_mul _
  have iEF : Integrable (fun w => (a - 1 / 2) * (X w ^ 2 - Y w ^ 2) +
      (a - 1 / 2) ^ 2 * (X w - Y w) ^ 2) μ := iE.add iF
  have eE : ∫ w, (a - 1 / 2) * (X w ^ 2 - Y w ^ 2) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub iX iY, hXY, sub_self, mul_zero]
  have eF : 0 ≤ ∫ w, (a - 1 / 2) ^ 2 * (X w - Y w) ^ 2 ∂μ :=
    integral_nonneg fun w => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [key, integral_add iH iEF, integral_add iE iF, eE]
  linarith
