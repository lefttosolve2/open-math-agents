import OMAStatements.S_arxiv_2103_02115
import Mathlib

lemma OMA.aux_norm (t : ℤ) (n : ℕ) (sign : ℝ) (hsign : sign ^ 2 = 1)
    (h : (t : ℝ) ^ 2 ≤ 4 * n) :
    ‖OMA.S_arxiv_2103_02115.quadraticRoot t n sign‖ = Real.sqrt n := by
  have hsq := Real.sq_sqrt (show 0 ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 by linarith)
  have h2 : ‖OMA.S_arxiv_2103_02115.quadraticRoot t n sign‖ ^ 2 = n := by
    rw [Complex.sq_norm, OMA.S_arxiv_2103_02115.quadraticRoot, Complex.normSq_mk]
    have e : sign * Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) / 2
        * (sign * Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) / 2)
        = sign ^ 2 * Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) ^ 2 / 4 := by ring
    rw [e, hsign, hsq]
    ring
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have hd1 : (1 : ℝ) ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have h1 : t ^ 2 + 1 ≤ 4 * (n : ℤ) := Int.add_one_le_iff.mpr ht
    have h2 : ((t ^ 2 + 1 : ℤ) : ℝ) ≤ ((4 * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hnpos : (0 : ℝ) < n := by nlinarith [sq_nonneg (t : ℝ)]
  have hs1 : 1 ≤ Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) := Real.one_le_sqrt.mpr hd1
  have hu := OMA.aux_norm t n 1 (by norm_num) (by linarith)
  have hv := OMA.aux_norm t n (-1) (by norm_num) (by linarith)
  have huv : 1 ≤ ‖OMA.S_arxiv_2103_02115.quadraticRoot t n 1
      - OMA.S_arxiv_2103_02115.quadraticRoot t n (-1)‖ := by
    have h1 := Complex.abs_im_le_norm (OMA.S_arxiv_2103_02115.quadraticRoot t n 1
      - OMA.S_arxiv_2103_02115.quadraticRoot t n (-1))
    have h2 : (OMA.S_arxiv_2103_02115.quadraticRoot t n 1
      - OMA.S_arxiv_2103_02115.quadraticRoot t n (-1)).im
        = Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) := by
      simp only [OMA.S_arxiv_2103_02115.quadraticRoot, Complex.sub_im]
      ring
    rw [h2, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    linarith
  have e : (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) = (Real.sqrt (4 * n)) ^ (k - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlt : Real.sqrt n ^ (k - 1) < Real.sqrt (4 * n) ^ (k - 1) :=
    pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hnpos.le (by linarith)) (Real.sqrt_nonneg _)
      (by omega)
  have hmain : ‖OMA.S_arxiv_2103_02115.traceFactor k t n‖ ≤ 2 * Real.sqrt n ^ (k - 1) := by
    unfold OMA.S_arxiv_2103_02115.traceFactor
    simp only []
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) huv).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, hu, hv]
    linarith
  rw [e]
  linarith
