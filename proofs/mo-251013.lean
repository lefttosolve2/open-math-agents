import OMAStatements.S_mo_251013
open OMA.S_mo_251013
namespace OMAAux_S_mo_251013

theorem main_aux :
    ∀ s : ℝ, 1 < s → s < 2 →
      Real.log (s - 1) * (riemannZeta (s : ℂ)).re < 0  := by
  intro s h1 h2
  have neg : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  refine mul_neg_of_neg_of_pos neg ?_
  have sm : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr h1)
    simpa using this
  have e : riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using h1), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [e, Complex.ofReal_re]
  refine sm.tsum_pos (fun n => by positivity) 0 ?_
  positivity
end OMAAux_S_mo_251013

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by exact @OMAAux_S_mo_251013.main_aux
