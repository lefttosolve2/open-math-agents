import OMAStatements.S_mo_107981
import Mathlib.Tactic

/-!
# Proof for MO 107981 (The two algebraic roots of the hitting-time equation)

With `d = √(1 - 4 p q s^2)` and `q s > 0`, `d^2 = 1 - 4 p q s^2` and `0 ≤ d`, so both
`lo = (1 - d) / (2 q s)` and `hi = (1 + d) / (2 q s)` satisfy `G = p s + q s G^2` by clearing
the denominator `2 q s ≠ 0` and substituting `d^2`. Since `0 ≤ d`, `1 - d ≤ 1 + d`, giving `lo ≤ hi`.
-/

/-- Proves `OMA.S_mo_107981.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  dsimp only
  set d : ℝ := Real.sqrt (1 - 4 * p * q * s ^ 2)
  have hd2 : d ^ 2 = 1 - 4 * p * q * s ^ 2 := Real.sq_sqrt hdisc
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hqs_ne : q * s ≠ 0 := hqs.ne'
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hqs_ne
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hqs_ne
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hq0, hs0]
    nlinarith [hd2]
  · field_simp [hq0, hs0]
    nlinarith [hd2]
  · exact div_le_div_of_nonneg_right (by linarith [hd0]) (by linarith [hqs])
