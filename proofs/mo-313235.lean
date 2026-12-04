import OMAStatements.S_mo_313235

namespace OMA.P_mo_313235

open OMA.S_mo_313235

theorem solution : ∀ L : ℝ, Real.pi < L → L < 2*Real.pi →
    (Real.pi/L)^2-1 < 0 ∧
    ∀ n : ℕ, 2 ≤ n → 0 ≤ (((n:ℝ)*Real.pi)/L)^2-1 := by
  intro L h1 h2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : 0 < L := lt_trans hpi h1
  constructor
  · have hlt : Real.pi / L < 1 := (div_lt_one hL).mpr h1
    have hnn : 0 ≤ Real.pi / L := div_nonneg hpi.le hL.le
    nlinarith
  · intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hge : 1 ≤ ((n : ℝ) * Real.pi) / L := by
      rw [one_le_div hL]
      nlinarith
    nlinarith

end OMA.P_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := OMA.P_mo_313235.solution
