import OMAStatements.S_mo_153154
open OMA.S_mo_153154
namespace OMAAux_S_mo_153154

theorem main_aux : ∀ n C : ℝ, 0 < n → 0 ≤ C →
    n^2/2 ≤ C*Real.sqrt (n^3) → n ≤ 4*C^2  := by
  intro n C hn hC h
  have hs : 0 ≤ Real.sqrt (n^3) := Real.sqrt_nonneg _
  have h2 : Real.sqrt (n^3) ^ 2 = n^3 := Real.sq_sqrt (by positivity)
  have h3 : (n^2/2)^2 ≤ (C*Real.sqrt (n^3))^2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, h2] at h3
  have h4 : 0 < n^3 := by positivity
  have h5 : n^3 * n ≤ n^3 * (4*C^2) := by nlinarith
  exact le_of_mul_le_mul_left h5 h4
end OMAAux_S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by exact @OMAAux_S_mo_153154.main_aux
