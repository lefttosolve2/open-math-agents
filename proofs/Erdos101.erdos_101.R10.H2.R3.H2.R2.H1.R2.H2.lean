import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H2 := by
  intro U C hU hC inc n hn m hm u hu v hv huv hnu hnv hmu hmv
  obtain ⟨hu_norm, hu2⟩ := hU u hu
  obtain ⟨hv_norm, hv2⟩ := hU v hv
  obtain ⟨hn_norm, hn_pos⟩ := hC n hn
  obtain ⟨hm_norm, hm_pos⟩ := hC m hm
  have hdu : 0 < 1 - u 2 := sub_pos.mpr hu2
  have hdv : 0 < 1 - v 2 := sub_pos.mpr hv2
  set du := 1 - u 2
  set dv := 1 - v 2
  set dx := u 0 * dv - v 0 * du
  set dy := u 1 * dv - v 1 * du
  have hdx_dy_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hzero
    push Not at hzero
    obtain ⟨hdx0, hdy0⟩ := hzero
    have hu0v : u 0 * dv = v 0 * du := sub_eq_zero.mp hdx0
    have hu1v : u 1 * dv = v 1 * du := sub_eq_zero.mp hdy0
    have hsq : (u 0 ^ 2 + u 1 ^ 2) * dv ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * du ^ 2 := by
      calc (u 0 ^ 2 + u 1 ^ 2) * dv ^ 2
        _ = (u 0 * dv) ^ 2 + (u 1 * dv) ^ 2 := by ring
        _ = (v 0 * du) ^ 2 + (v 1 * du) ^ 2 := by rw [hu0v, hu1v]
        _ = (v 0 ^ 2 + v 1 ^ 2) * du ^ 2 := by ring
    have hu12 : u 0 ^ 2 + u 1 ^ 2 = du * (1 + u 2) := by
      have : u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 := by linarith only [hu_norm]
      rw [this]
      simp only [du]
      ring
    have hv12 : v 0 ^ 2 + v 1 ^ 2 = dv * (1 + v 2) := by
      have : v 0 ^ 2 + v 1 ^ 2 = 1 - v 2 ^ 2 := by linarith only [hv_norm]
      rw [this]
      simp only [dv]
      ring
    have hprod : (du * dv) * ((1 + u 2) * dv - (1 + v 2) * du) = 0 := by
      linear_combination hsq - dv ^ 2 * hu12 + du ^ 2 * hv12
    have hduv_pos : 0 < du * dv := mul_pos hdu hdv
    have hlin : (1 + u 2) * dv - (1 + v 2) * du = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hduv_pos.ne'
    have hu2v2 : u 2 = v 2 := by
      have h1 : (1 + u 2) * dv - (1 + v 2) * du = 2 * (u 2 - v 2) := by
        simp only [du, dv]
        ring
      linarith only [hlin, h1]
    have hdu_eq : du = dv := by simp only [du, dv, hu2v2]
    have hu0_eq : u 0 = v 0 := mul_right_cancel₀ hdv.ne' (by rw [hu0v, hdu_eq])
    have hu1_eq : u 1 = v 1 := mul_right_cancel₀ hdv.ne' (by rw [hu1v, hdu_eq])
    apply huv
    ext i
    fin_cases i
    · exact hu0_eq
    · exact hu1_eq
    · exact hu2v2
  have hnd : n 0 * dx + n 1 * dy = 0 := by
    dsimp [inc] at hnu hnv
    linear_combination dv * hnu - du * hnv
  have hmd : m 0 * dx + m 1 * dy = 0 := by
    dsimp [inc] at hmu hmv
    linear_combination dv * hmu - du * hmv
  have hdet_x : (n 0 * m 1 - n 1 * m 0) * dx = 0 := by
    linear_combination m 1 * hnd - n 1 * hmd
  have hdet_y : (n 0 * m 1 - n 1 * m 0) * dy = 0 := by
    linear_combination -m 0 * hnd + n 0 * hmd
  have hdet : n 0 * m 1 - n 1 * m 0 = 0 := by
    rcases hdx_dy_ne with hdx | hdy
    · exact (mul_eq_zero.mp hdet_x).resolve_right hdx
    · exact (mul_eq_zero.mp hdet_y).resolve_right hdy
  have hdot_sq : (n 0 * m 0 + n 1 * m 1) ^ 2 = 1 := by
    have hid : (n 0 * m 0 + n 1 * m 1) ^ 2 + (n 0 * m 1 - n 1 * m 0) ^ 2 =
        (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by ring
    rw [hdet, hn_norm, hm_norm] at hid
    linarith only [hid]
  have hdot_cases : n 0 * m 0 + n 1 * m 1 = 1 ∨ n 0 * m 0 + n 1 * m 1 = -1 := by
    have hfac : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by
      linarith only [hdot_sq]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith only [h1]
    · right; linarith only [h2]
  have hdot : n 0 * m 0 + n 1 * m 1 = 1 := by
    rcases hdot_cases with h1 | hm1
    · exact h1
    · exfalso
      have hsum_sq : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
        linear_combination hn_norm + hm_norm + 2 * hm1
      have ha : 0 ≤ (n 0 + m 0) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (n 1 + m 1) ^ 2 := sq_nonneg _
      have h0 : n 0 + m 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hsum_sq, ha, hb])
      have h1 : n 1 + m 1 = 0 := sq_eq_zero_iff.mp (by linarith only [hsum_sq, ha, hb])
      rcases hn_pos with hn0 | ⟨hn0, hn1⟩ <;> rcases hm_pos with hm0 | ⟨hm0, hm1⟩
      · linarith only [hn0, hm0, h0]
      · linarith only [hn0, hm0, h0]
      · linarith only [hn0, hm0, h0]
      · linarith only [hn1, hm1, h1]
  have hdiff_sq : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
    linear_combination hn_norm + hm_norm - 2 * hdot
  have ha : 0 ≤ (n 0 - m 0) ^ 2 := sq_nonneg _
  have hb : 0 ≤ (n 1 - m 1) ^ 2 := sq_nonneg _
  have hn0m0 : n 0 = m 0 := by
    have : n 0 - m 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hdiff_sq, ha, hb])
    linarith only [this]
  have hn1m1 : n 1 = m 1 := by
    have : n 1 - m 1 = 0 := sq_eq_zero_iff.mp (by linarith only [hdiff_sq, ha, hb])
    linarith only [this]
  have hn2m2 : n 2 = m 2 := by
    dsimp [inc] at hnu hmu
    have hprod : (n 2 - m 2) * du = 0 := by
      linear_combination hnu - hmu - u 0 * hn0m0 - u 1 * hn1m1
    have : n 2 - m 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hdu.ne'
    linarith only [this]
  ext i
  fin_cases i
  · exact hn0m0
  · exact hn1m1
  · exact hn2m2
