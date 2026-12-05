import OMAStatements.S_mo_313235
open OMA.S_mo_313235
namespace OMAAux_S_mo_313235

theorem main_aux : ∀ L : ℝ, Real.pi < L → L < 2*Real.pi →
    (Real.pi/L)^2-1 < 0 ∧
    ∀ n : ℕ, 2 ≤ n → 0 ≤ (((n:ℝ)*Real.pi)/L)^2-1  := by
  intro L h1 h2
  have pp := Real.pi_pos
  have L0 : 0 < L := pp.trans h1
  have lt1 : Real.pi / L < 1 := (div_lt_one L0).mpr h1
  have pos : 0 < Real.pi / L := div_pos pp L0
  have half : 1 / 2 < Real.pi / L := by
    rw [lt_div_iff₀ L0]
    linarith
  constructor
  · nlinarith
  · intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (n : ℝ) * Real.pi / L = n * (Real.pi / L) := mul_div_assoc _ _ _
    have : 1 ≤ (n : ℝ) * Real.pi / L := by
      rw [e]
      have := mul_le_mul hn' half.le (by norm_num) (Nat.cast_nonneg n)
      linarith
    nlinarith
end OMAAux_S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by exact @OMAAux_S_mo_313235.main_aux
