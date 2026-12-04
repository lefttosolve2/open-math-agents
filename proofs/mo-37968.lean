import OMAStatements.S_mo_37968

namespace OMA.P_mo_37968

open OMA.S_mo_37968

theorem solution : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y z : E),
    dist ((1/2:ℝ) • (x+y)) ((1/2:ℝ) • (x+z)) = dist y z / 2 := by
  intro E _ _ x y z
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub,
    show x + y - (x + z) = y - z by abel,
    norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

end OMA.P_mo_37968

theorem OMA.solution : type_of% @OMA.S_mo_37968.main := OMA.P_mo_37968.solution
