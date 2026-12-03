import OMAStatements.S_arxiv_2605_21769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769.main := by
  open OMA.S_arxiv_2605_21769 in
  intro n hn l hl hl0
  let A : ℝ := n - 1 + l / (1 + l)
  let B : ℝ := n + 1 - 3 * l / (1 + l)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : 0 < 1 + l := by linarith
  have hB : 0 < B := by
    dsimp [B]
    have := div_neg_of_neg_of_pos (show 3 * l < 0 by linarith) hd
    linarith
  have hA : A = ((n : ℝ) * (1 + l) - 1) / (1 + l) := by
    dsimp [A]
    field_simp
    ring
  have h1 : gamma0 n l 1 = -4 / (1 + l) := by
    unfold gamma0
    field_simp
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro h p hp
    have hmul : (1 + l) * (n : ℝ) ≤ 1 := (le_div_iff₀ hn0).1 (by linarith)
    have hAn : A ≤ 0 := by rw [hA]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le
    change A * p ^ 2 - B * p - 2 < 0
    have hneg := mul_nonpos_of_nonpos_of_nonneg hAn (sq_nonneg p)
    have hpos := mul_pos hB (show 0 < p by linarith)
    linarith
  · intro h
    have hmul : 1 < (1 + l) * (n : ℝ) := (div_lt_iff₀ hn0).1 (by linarith)
    have hAp : 0 < A := by rw [hA]; exact div_pos (by nlinarith) hd
    let d := Real.sqrt (B ^ 2 + 8 * A)
    have hd2 : d ^ 2 = B ^ 2 + 8 * A := Real.sq_sqrt (by positivity)
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hdB : B < d := by
      by_contra! hBd
      nlinarith [mul_nonneg (sub_nonneg.mpr hBd) (show 0 ≤ B + d by positivity)]
    let q := (B + d) / (2 * A)
    let r := (B - d) / (2 * A)
    have hq : 0 < q := by dsimp [q]; positivity
    have hr : r < 0 := by dsimp [r]; exact div_neg_of_neg_of_pos (sub_neg.mpr hdB) (by positivity)
    have hsum : q + r = B / A := by
      dsimp [q,r]
      field_simp
      ring
    have hprod : q * r = -2 / A := by
      dsimp [q,r]
      field_simp
      nlinarith only [hd2]
    have hsum' : A * (q + r) = B := by rw [hsum]; field_simp
    have hprod' : A * (q * r) = -2 := by rw [hprod]; field_simp
    have hfactor (p : ℝ) : gamma0 n l p = (A * (p - q)) * (p - r) := by
      change A * p ^ 2 - B * p - 2 = _
      linear_combination p * hsum' - hprod'
    have hq1 : 1 < q := by
      by_contra! hp
      have hnon : 0 ≤ gamma0 n l 1 := by
        rw [hfactor]
        exact mul_nonneg (mul_nonneg hAp.le (sub_nonneg.mpr hp)) (by linarith)
      rw [h1] at hnon
      exact (not_lt_of_ge hnon) (div_neg_of_neg_of_pos (by norm_num) hd)
    refine ⟨q, ⟨hq, by simp [hfactor], ?_⟩, hq1, ?_⟩
    · intro p hp hz
      rw [hfactor] at hz
      rcases mul_eq_zero.mp hz with hL | hR
      · exact sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hAp.ne')
      · linarith
    · intro p hp hpq
      rw [hfactor]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hAp (sub_neg.mpr hpq)) (by linarith)
