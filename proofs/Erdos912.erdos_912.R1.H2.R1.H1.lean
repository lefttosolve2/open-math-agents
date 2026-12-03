import OMAReductions.R_Erdos912_erdos_912_R1_H2_R1
import Mathlib

/-!
# Erdos912.erdos_912.R1.H2.R1.H1: the uniform cross-difference bound gives a limit

With `s n = (n / log n) ^ (1/2)`, positive for `n ≥ 2`, the hypothesis says
`|h j / s j - h k / s k| ≤ 1 / m` for `N ≤ j ≤ k`, so the normalised sequence is Cauchy and
converges in `ℝ`.
-/

namespace OMA.E912H1

noncomputable def sr (n : ℕ) : ℝ := ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)

lemma sr_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sr n := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (Real.log_pos h1)) _

end OMA.E912H1

open OMA.E912H1 in
theorem OMA.solution : OMA.R_Erdos912_erdos_912_R1_H2_R1.H1 := by
  intro hA
  have hc : CauchySeq (fun n : ℕ => (Erdos912.h n : ℝ) / sr n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN2, hN⟩ := hA (m + 1) (by omega)
    refine ⟨N, fun n hn => ?_⟩
    have h : ((m + 1 : ℕ) : ℝ) * |(Erdos912.h N : ℝ) * sr n - (Erdos912.h n : ℝ) * sr N| ≤
        sr N * sr n := hN N n le_rfl hn
    push_cast at h
    have sN := sr_pos hN2
    have sn := sr_pos (le_trans hN2 hn)
    rw [Real.dist_eq]
    have key : (Erdos912.h n : ℝ) / sr n - (Erdos912.h N : ℝ) / sr N =
        -(((Erdos912.h N : ℝ) * sr n - (Erdos912.h n : ℝ) * sr N) / (sr N * sr n)) := by
      field_simp
      ring
    rw [key, abs_neg, abs_div, abs_of_pos (mul_pos sN sn), div_lt_iff₀ (mul_pos sN sn)]
    have hm' : 1 < ε * ((m : ℝ) + 1) := by
      rw [div_lt_iff₀ hε] at hm
      nlinarith
    rcases (abs_nonneg ((Erdos912.h N : ℝ) * sr n - (Erdos912.h n : ℝ) * sr N)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · nlinarith [mul_lt_mul_of_pos_right hm' h0, mul_le_mul_of_nonneg_left h hε.le]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L, hL⟩
