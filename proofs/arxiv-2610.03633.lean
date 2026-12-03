import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

theorem OMA.core {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (gy : Y → Y) (μ t : ℝ) (hμ : 0 < μ) (ht : 0 < t)
    (hmono : ∀ y z, μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ)
    (u v a a' : Y) (hu : gy u + t • a = 0) (hv : gy v + t • a' = 0) :
    ‖u - v‖ ≤ (t / μ) * ‖a - a'‖ := by
  have h1 := hmono u v
  have hd : gy u - gy v = -(t • (a - a')) := by
    rw [eq_neg_of_add_eq_zero_left hu, eq_neg_of_add_eq_zero_left hv, smul_sub]; abel
  rw [hd, inner_neg_left, inner_smul_left] at h1
  have h2 : -(⟪a - a', u - v⟫_ℝ) ≤ ‖a - a'‖ * ‖u - v‖ := by
    have := abs_real_inner_le_norm (a - a') (u - v)
    linarith [neg_abs_le (⟪a - a', u - v⟫_ℝ)]
  simp only [conj_trivial] at h1
  have h3 : μ * ‖u - v‖ ^ 2 ≤ t * (‖a - a'‖ * ‖u - v‖) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  rcases (norm_nonneg (u - v)).eq_or_lt with h | h
  · rw [← h]; nlinarith [norm_nonneg (a - a')]
  · nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hL y₀ yt h0 hyt a a' ha ha'
  intro ht'
  have h2 := OMA.core gy μ t hμ ht hmono (yt a) (yt a') a a' (hyt a) (hyt a')
  refine ⟨?_, h2, ?_⟩
  · have h1 := OMA.core gy μ t hμ ht hmono (yt a) y₀ a 0 (hyt a) (by simp [h0])
    rw [sub_zero] at h1
    calc ‖yt a - y₀‖ ≤ (t / μ) * ‖a‖ := h1
      _ ≤ (t / μ) * Cf := by gcongr
      _ = t * Cf / μ := by ring
  · have e : ht' a - ht' a' = t⁻¹ • (gx (yt a) - gx (yt a')) := by
      simp only [ht']
      rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hl := hL.norm_sub_le (yt a) (yt a')
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖ ≤ t⁻¹ * ((L : ℝ) * ‖yt a - yt a'‖) := by gcongr
      _ ≤ t⁻¹ * ((L : ℝ) * ((t / μ) * ‖a - a'‖)) := by gcongr
      _ = ((L : ℝ) / μ) * ‖a - a'‖ := by field_simp
