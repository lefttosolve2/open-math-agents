import OMAStatements.S_mo_251013

namespace OMA.P_mo_251013
open OMA.S_mo_251013

theorem solution :
    ∀ s : ℝ, 1 < s → s < 2 →
      Real.log (s - 1) * (riemannZeta (s : ℂ)).re < 0 := by
  intro s hs1 hs2
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hzeta_pos : 0 < (riemannZeta (s : ℂ)).re := by
    have hre : 1 < (s : ℂ).re := by simpa using hs1
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    have hterm : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (s : ℂ)).re = 1 / ((n : ℝ) + 1) ^ s := by
      intro n
      have hcast : ((n : ℂ) + 1) ^ (s : ℂ) = ((((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            Complex.ofReal_cpow (by positivity)]
      rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hsumR : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) := by
      have hp := (Real.summable_one_div_nat_rpow (p := s)).mpr hs1
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hp.comp_injective Nat.succ_injective
    have hsumC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s : ℂ)) := by
      refine Summable.of_norm ?_
      have hnorm : (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ (s : ℂ)‖) = fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
        ext n
        have hcast : ((n : ℂ) + 1) ^ (s : ℂ) = ((((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
              Complex.ofReal_cpow (by positivity)]
        rw [hcast, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      exact hsumR
    have hre_tsum : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ)).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
      rw [Complex.re_tsum hsumC]
      simp_rw [hterm]
    rw [hre_tsum]
    have hle : 1 / ((0 : ℝ) + 1) ^ s ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
      simpa using hsumR.le_tsum 0 (fun n _ => by positivity)
    have h0pos : (0 : ℝ) < 1 / ((0 : ℝ) + 1) ^ s := by positivity
    linarith
  exact mul_neg_of_neg_of_pos hlog hzeta_pos

end OMA.P_mo_251013

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := OMA.P_mo_251013.solution
