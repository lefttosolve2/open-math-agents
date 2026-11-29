import OMAReductions.R_Erdos212_erdos_212_R1
import Mathlib

-- Step Erdos212.erdos_212.R1.H1: hypothesis H1 of reduction Erdos212.erdos_212.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos212_erdos_212_R1.H1 := by
  unfold OMA.R_Erdos212_erdos_212_R1.H1
  rintro ⟨x, y, hd, hr⟩
  refine ⟨Set.range (fun n => (⟨x n, y n⟩ : ℂ)), ?_, ?_⟩
  · rw [Metric.dense_iff]
    intro w ε hε
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show w.re - ε / 4 < w.re + ε / 4 by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w.im - ε / 4 < w.im + ε / 4 by linarith)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    obtain ⟨n, hn⟩ := hd p q (j + 1) (by omega)
    refine ⟨⟨x n, y n⟩, ?_, ⟨n, rfl⟩⟩
    rw [Metric.mem_ball]
    have h1 : dist (⟨x n, y n⟩ : ℂ) ⟨p, q⟩ < ε / 2 := by
      rw [Complex.dist_eq_re_im, Real.sqrt_lt' (by linarith)]
      simp only
      have hk : (0:ℝ) < (j:ℝ) + 1 := by positivity
      have : 1 / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ (ε / 2) ^ 2 := by
        push_cast
        rw [one_div, ← inv_pow, ← one_div]
        exact pow_le_pow_left₀ (by positivity) hj.le 2
      linarith
    have h2 : dist (⟨p, q⟩ : ℂ) w < ε / 2 := by
      rw [Complex.dist_eq_re_im, Real.sqrt_lt' (by linarith)]
      simp only
      have ha : |(p:ℝ) - w.re| < ε / 4 := by rw [abs_lt]; constructor <;> linarith
      have hb : |(q:ℝ) - w.im| < ε / 4 := by rw [abs_lt]; constructor <;> linarith
      have ha2 : ((p:ℝ) - w.re) ^ 2 < (ε / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ ha (abs_nonneg _) (by norm_num)
      have hb2 : ((q:ℝ) - w.im) ^ 2 < (ε / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hb (abs_nonneg _) (by norm_num)
      nlinarith
    calc dist (⟨x n, y n⟩ : ℂ) w ≤ dist (⟨x n, y n⟩ : ℂ) ⟨p, q⟩ + dist (⟨p, q⟩ : ℂ) w :=
          dist_triangle _ _ _
      _ < ε := by linarith
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    obtain ⟨r, hr0, hrr⟩ := hr m n
    refine ⟨r, ?_⟩
    rw [Complex.dist_eq_re_im]
    simp only
    rw [hrr, Real.sqrt_sq (by exact_mod_cast hr0)]
