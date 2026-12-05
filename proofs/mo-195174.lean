import OMAStatements.S_mo_195174
open OMA.S_mo_195174
namespace OMAAux_S_mo_195174

theorem main_aux : ∀ ξ : ℝ, Irrational ξ → {q : ℚ | |ξ - q| < 1 / (q.den : ℝ) ^ 2}.Infinite  := by
  intro ξ h
  exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational h
end OMAAux_S_mo_195174

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by exact @OMAAux_S_mo_195174.main_aux
