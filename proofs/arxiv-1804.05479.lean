import OMAStatements.S_arxiv_1804_05479
import Mathlib

/-!
Reversing the drift replaces rho by -rho, and exitRatio (-rho) u v = -1 - exitRatio rho u v
(invert both exponentials). Substituting this identity into both conditional means and
simplifying the linear expressions shows they are unchanged.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  have key : ∀ rho u v : ℝ, rho ≠ 0 → u ≠ v →
      OMA.S_arxiv_1804_05479.exitRatio (-rho) u v =
        -1 - OMA.S_arxiv_1804_05479.exitRatio rho u v := by
    intro rho u v hr huv
    unfold OMA.S_arxiv_1804_05479.exitRatio
    have hE : Real.exp (-2 * -rho * u) = (Real.exp (-2 * rho * u))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hF : Real.exp (-2 * -rho * v) = (Real.exp (-2 * rho * v))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hne : Real.exp (-2 * rho * v) ≠ Real.exp (-2 * rho * u) := by
      intro h
      have h2 := Real.exp_injective h
      have h3 : (-2 * rho) ≠ 0 := by
        intro h4; apply hr; linarith
      exact huv (mul_left_cancel₀ h3 h2).symm
    have hE0 := Real.exp_pos (-2 * rho * u)
    have hF0 := Real.exp_pos (-2 * rho * v)
    rw [hE, hF]
    generalize Real.exp (-2 * rho * u) = E at *
    generalize Real.exp (-2 * rho * v) = F at *
    have h1 : F - E ≠ 0 := sub_ne_zero.mpr hne
    have h2 : F⁻¹ - E⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact hne (inv_injective h)
    have h3 : F⁻¹ - E⁻¹ = (E - F) / (E * F) := by
      field_simp
    rw [h3]
    have h4 : E - F ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    field_simp
    ring
  intro x a b d v hb ha hd hv
  have hr : d / v ≠ 0 := div_ne_zero hd hv.ne'
  have hn : -d / v = -(d / v) := neg_div v d
  unfold OMA.S_arxiv_1804_05479.upperMean OMA.S_arxiv_1804_05479.lowerMean
  rw [hn, key _ a b hr (by linarith), key _ x b hr (by linarith), key _ a x hr (by linarith)]
  generalize OMA.S_arxiv_1804_05479.exitRatio (d / v) a b = A
  generalize OMA.S_arxiv_1804_05479.exitRatio (d / v) x b = B
  generalize OMA.S_arxiv_1804_05479.exitRatio (d / v) a x = C
  constructor <;> field_simp <;> ring
