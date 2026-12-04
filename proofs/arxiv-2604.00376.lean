import OMAStatements.S_arxiv_2604_00376
import Mathlib

open OMA.S_arxiv_2604_00376


theorem X_main :
    ∀ a : ℝ, 0 < a → a < 1 / 3 →
      4 * Real.pi * a <
        (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal ∧
      ∀ radius : ℝ, 1 < radius → ¬ ∃ profile, IsRadialSolution a radius profile := by
  intro a ha0 ha1
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_pos]
  · rintro R hR ⟨p, flux, -, hfc, h0, -, hd1, hd2, -, hend⟩
    have hc1 : ContinuousOn (fun r => flux r + r ^ 3 / 3) (Set.Icc 0 1) :=
      ((hfc.mono (Set.Icc_subset_Icc le_rfl hR.le))).add (by fun_prop)
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun r => flux r + r ^ 3 / 3)
      (fun _ => (0 : ℝ)) zero_lt_one hc1 (fun x hx => by
        have := (hd1 x hx).add ((hasDerivAt_pow 3 x).div_const 3)
        exact this.congr_deriv (by norm_num))
    have hf1 : flux 1 = -1 / 3 := by
      rw [h0] at hcd; norm_num at hcd; linarith
    obtain ⟨c2, hc2, hcd2⟩ := exists_hasDerivAt_eq_slope flux (fun _ => (0 : ℝ)) hR
      (hfc.mono (Set.Icc_subset_Icc zero_le_one le_rfl)) hd2
    have hR1 : R - 1 ≠ 0 := by linarith
    have hfR : flux R = -1 / 3 := by
      have : (flux R - flux 1) = 0 := by
        rw [eq_div_iff hR1] at hcd2; linarith
      linarith
    rw [hfR] at hend
    have hRpos : 0 < R := by linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < R ^ 2)] at hend
    norm_num at hend
    have h8 : 1 < R ^ 8 := one_lt_pow₀ hR (by norm_num)
    field_simp at hend
    nlinarith


theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00376.main := X_main
