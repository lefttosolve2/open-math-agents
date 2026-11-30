import OMAStatements.S_arxiv_2103_02115

open OMA.S_arxiv_2103_02115

private lemma root_norm (t : ℤ) (n : ℕ) (s : ℝ)
    (hd : 0 ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2) (hs : s ^ 2 = 1) :
    ‖quadraticRoot t n s‖ = Real.sqrt n := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  change ((t : ℝ) / 2) * ((t : ℝ) / 2) +
    (s * √(4 * (n : ℝ) - (t : ℝ) ^ 2) / 2) *
      (s * √(4 * (n : ℝ) - (t : ℝ) ^ 2) / 2) = (n : ℝ)
  calc
    _ = (t : ℝ) ^ 2 / 4 + s ^ 2 * (√(4 * (n : ℝ) - (t : ℝ) ^ 2)) ^ 2 / 4 := by ring
    _ = _ := by rw [hs, Real.sq_sqrt hd]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk h
  have hd : 1 ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have hi : (1 : ℤ) ≤ 4 * (n : ℤ) - t ^ 2 := by omega
    exact_mod_cast hi
  have hn : 0 < (n : ℝ) := by nlinarith
  let u := quadraticRoot t n 1
  let v := quadraticRoot t n (-1)
  have hu : ‖u‖ = Real.sqrt n := root_norm t n 1 (by linarith) (by norm_num)
  have hv : ‖v‖ = Real.sqrt n := root_norm t n (-1) (by linarith) (by norm_num)
  let d := Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2)
  have huv : u - v = (d : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [u, v, d, quadraticRoot, Complex.mul_re, Complex.mul_im] <;> ring
  have hdenom : 1 ≤ ‖u - v‖ := by
    rw [huv, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (by simpa [d] using Real.sqrt_le_sqrt hd)
  have hnum := norm_sub_le (u ^ (k - 1)) (v ^ (k - 1))
  rw [norm_pow, norm_pow, hu, hv, ← two_mul] at hnum
  have hpow : (Real.sqrt n) ^ (k - 1) = (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le,
      Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    congr 1
    ring
  change ‖(u ^ (k - 1) - v ^ (k - 1)) / (u - v)‖ < _
  rw [norm_div]
  calc
    _ ≤ 2 * (Real.sqrt n) ^ (k - 1) := by
      apply (div_le_iff₀ (by linarith : 0 < ‖u - v‖)).2
      exact hnum.trans (le_mul_of_one_le_right (by positivity) hdenom)
    _ < _ := by
      rw [hpow]
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      apply Real.rpow_lt_rpow hn.le (by linarith)
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
