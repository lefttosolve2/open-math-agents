import OMAStatements.S_arxiv_2103_02115

namespace OMA.P_arxiv_2103_02115

open OMA.S_arxiv_2103_02115

theorem solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have hdisc_int : (1 : ℤ) ≤ 4 * (n : ℤ) - t ^ 2 := by omega
  have hdisc : (1 : ℝ) ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by exact_mod_cast hdisc_int
  have hdisc_nonneg : 0 ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) ≤ (t : ℝ) ^ 2 := sq_nonneg _
    linarith
  set u := quadraticRoot t n 1
  set v := quadraticRoot t n (-1)
  have hnu : ‖u‖ = Real.sqrt (n : ℝ) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp [u, quadraticRoot]
    have hsq : Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 :=
      Real.sq_sqrt hdisc_nonneg
    congr 1
    nlinarith [hsq]
  have hnv : ‖v‖ = Real.sqrt (n : ℝ) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp [v, quadraticRoot]
    have hsq : Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 :=
      Real.sq_sqrt hdisc_nonneg
    congr 1
    nlinarith [hsq]
  have hdiff : 1 ≤ ‖u - v‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : (u - v).re = 0 := by dsimp [u, v, quadraticRoot]; ring
    have him : (u - v).im = Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) := by
      dsimp [u, v, quadraticRoot]; ring
    rw [hre, him]
    have hsq : Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 :=
      Real.sq_sqrt hdisc_nonneg
    have hge1 : 1 ≤ 0 * 0 + Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) *
        Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) := by
      nlinarith [hsq]
    simpa using Real.sqrt_le_sqrt hge1
  have hnum : ‖u ^ (k - 1) - v ^ (k - 1)‖ ≤ 2 * (Real.sqrt (n : ℝ)) ^ (k - 1) := by
    calc
      ‖u ^ (k - 1) - v ^ (k - 1)‖ ≤ ‖u ^ (k - 1)‖ + ‖v ^ (k - 1)‖ := norm_sub_le _ _
      _ = ‖u‖ ^ (k - 1) + ‖v‖ ^ (k - 1) := by rw [norm_pow, norm_pow]
      _ = 2 * (Real.sqrt (n : ℝ)) ^ (k - 1) := by rw [hnu, hnv]; ring
  have hpow : (Real.sqrt (n : ℝ)) ^ (k - 1) = (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk1]
    ring
  have hstrict : (n : ℝ) ^ (((k : ℝ) - 1) / 2) < (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
    have hexp : 0 < ((k : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact Real.rpow_lt_rpow hn_pos.le (by linarith) hexp
  change ‖(u ^ (k - 1) - v ^ (k - 1)) / (u - v)‖ < 2 * (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2)
  rw [norm_div]
  have hdiv_le : ‖u ^ (k - 1) - v ^ (k - 1)‖ / ‖u - v‖ ≤ ‖u ^ (k - 1) - v ^ (k - 1)‖ :=
    div_le_self (norm_nonneg _) hdiff
  linarith [hdiv_le, hnum, hpow, hstrict]

end OMA.P_arxiv_2103_02115

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main :=
  OMA.P_arxiv_2103_02115.solution
