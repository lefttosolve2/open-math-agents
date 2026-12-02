import OMAStatements.S_arxiv_2006_11762

open OMA.S_arxiv_2006_11762

namespace OMA.P_arxiv_2006_11762

theorem mainT : ∀ (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)), x ≠ y → x ≠ -y →
    (inner ℝ x y ≠ 0 →
      tauMinus x y = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x + y‖ * ‖x - y‖) / (2 * inner ℝ x y) ∧
      calR x y (tauMinus x y) = 0) ∧
    (-1 < tauMinus x y ∧ tauMinus x y < 1) ∧
    1 - tauMinus x y = 2 * ‖x - y‖ / (‖x + y‖ + ‖x - y‖) ∧
    1 + tauMinus x y = 2 * ‖x + y‖ / (‖x + y‖ + ‖x - y‖) ∧
    calQ x y (tauMinus x y) * (‖x - y‖ * ‖x + y‖ + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2) =
      -(2 * ‖x - y‖ * ‖x + y‖) * calD x y ∧
    (‖x - y‖ * ‖x + y‖ + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2 ≠ 0 →
      calQ x y (tauMinus x y) = -(2 * ‖x - y‖ * ‖x + y‖) /
        (‖x - y‖ * ‖x + y‖ + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2) * calD x y) := by
  intro d x y hxy hxy'
  have hu : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hv : 0 < ‖x + y‖ := by
    apply norm_pos_iff.mpr
    intro h; exact hxy' (eq_neg_of_add_eq_zero_left h)
  have hsub := norm_sub_sq_real x y
  have hadd := norm_add_sq_real x y
  set u := ‖x - y‖ with hu_def
  set v := ‖x + y‖ with hv_def
  set s := inner ℝ x y with hs_def
  have hs : s = (v ^ 2 - u ^ 2) / 4 := by linarith
  have hx2 : ‖x‖ ^ 2 = (u ^ 2 + v ^ 2) / 2 - ‖y‖ ^ 2 := by linarith
  have htau : tauMinus x y = (v - u) / (v + u) := by
    unfold tauMinus
    rw [← hu_def, ← hv_def, ← hs_def, hx2, hs]
    have h1 : (u ^ 2 + v ^ 2) / 2 - ‖y‖ ^ 2 + ‖y‖ ^ 2 + u * v = (v + u) ^ 2 / 2 := by ring
    rw [h1]
    field_simp
    ring
  have hD : calD x y = 1 + s ^ 2 - (u ^ 2 + v ^ 2) / 2 := by
    unfold calD; rw [← hs_def, hx2]; ring
  have hQ : ∀ τ, calQ x y τ = (τ - s) ^ 2 - (1 + s ^ 2 - (u ^ 2 + v ^ 2) / 2) := by
    intro τ; unfold calQ; rw [hD, ← hs_def]
  have hpos : 0 < v + u := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs0
    rw [hs] at hs0
    have hne2 : v ^ 2 - u ^ 2 ≠ 0 := by
      intro h; apply hs0; rw [h]; ring
    have hvu : v - u ≠ 0 := by
      intro h; apply hne2
      have : v = u := by linarith
      rw [this]; ring
    have hvu' : v + u ≠ 0 := hpos.ne'
    have e1 : tauMinus x y = (‖x‖ ^ 2 + ‖y‖ ^ 2 - v * u) / (2 * s) := by
      rw [htau, hx2, hs]
      rw [div_eq_div_iff hvu' (by intro h; apply hne2; linarith)]
      ring
    refine ⟨e1, ?_⟩
    unfold calR
    rw [← hs_def, e1, hx2, hs]
    have h4 : (v ^ 2 - u ^ 2) / 4 ≠ 0 := hs0
    field_simp
    ring
  · rw [htau]
    constructor
    · rw [lt_div_iff₀ hpos]; linarith
    · rw [div_lt_iff₀ hpos]; linarith
  · rw [htau]; field_simp; ring
  · rw [htau]; field_simp; ring
  · rw [hQ, htau, hx2, hD, hs]
    field_simp
    ring
  · intro hne
    have key : calQ x y (tauMinus x y) * (u * v + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * s ^ 2) =
        -(2 * u * v) * calD x y := by
      rw [hQ, htau, hx2, hD, hs]
      field_simp
      ring
    field_simp
    linarith

end OMA.P_arxiv_2006_11762

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := OMA.P_arxiv_2006_11762.mainT
