import OMAStatements.S_arxiv_2605_06845

-- Proof against a statement another account has sent (pull request 138668); not merged yet.
-- Put L = log x >= 1/M and y0 = x / (M L). If y < y0 then either y <= 1 (so M y log y <= 0 < x)
-- or 1 < y < y0 and y log y < y0 log y0 <= y0 L = x / M, contradicting x <= M y log y.

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hex
  set L := Real.log x with hL
  have hL1 : 1 / M ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hex
    rwa [Real.log_exp] at this
  have hML : 1 ≤ M * L := by
    have := mul_le_mul_of_nonneg_left hL1 hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL1
  set y0 := x / (M * L) with hy0
  have hy0pos : 0 < y0 := by positivity
  by_contra hlt
  push_neg at hlt
  rcases le_or_gt y 1 with hy1 | hy1
  · have hlog : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
    have : M * y * Real.log y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
    linarith
  · have hlogy : 0 < Real.log y := Real.log_pos hy1
    have hlog_lt : Real.log y < Real.log y0 := Real.log_lt_log hy hlt
    have hprod : y * Real.log y < y0 * Real.log y0 :=
      mul_lt_mul'' hlt hlog_lt hy.le hlogy.le
    have hlog0 : Real.log y0 ≤ L := by
      rw [hy0, Real.log_div hx.ne' (by positivity)]
      have := Real.log_nonneg hML
      linarith
    have hy0L : y0 * L = x / M := by
      rw [hy0]; field_simp
    have h1 : y0 * Real.log y0 ≤ x / M := by
      rw [← hy0L]; exact mul_le_mul_of_nonneg_left hlog0 hy0pos.le
    have h2 : M * (y * Real.log y) < M * (x / M) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hprod h1) hM
    rw [mul_div_cancel₀ x hM.ne'] at h2
    have : M * y * Real.log y = M * (y * Real.log y) := by ring
    linarith
