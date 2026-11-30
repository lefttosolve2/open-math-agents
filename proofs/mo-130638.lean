import OMAStatements.S_mo_130638

/-!
Write `(a n, b n) = agm β n` and `(x n, y n, z n) = magm β n`. By induction
`x n - z n = 2 ^ n * a n ^ 2` and `y n - z n = 2 ^ n * b n ^ 2`: indeed
`√((x - z) (y - z)) = 2 ^ n a b`, so `x' - z' = ((x - z) + (y - z)) / 2 + 2 ^ n a b
= 2 ^ (n + 1) ((a + b) / 2) ^ 2` and `y' - z' = 2 ^ (n + 1) a b`. Hence
`x (n + 1) = x n - (x n - y n) / 2 = x n - 2 ^ n (a n ^ 2 - b n ^ 2) / 2`.
-/

namespace MO130638

open OMA.S_mo_130638

theorem agm_pos (β : ℝ) (hβ : 1 < β) : ∀ n : ℕ, 0 < (agm β n).1 ∧ 0 < (agm β n).2 := by
  intro n
  induction n with
  | zero =>
    constructor
    · show 0 < β
      linarith
    · show (0 : ℝ) < 1
      norm_num
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · show 0 < ((agm β n).1 + (agm β n).2) / 2
      linarith
    · show 0 < Real.sqrt ((agm β n).1 * (agm β n).2)
      exact Real.sqrt_pos.mpr (mul_pos h1 h2)

theorem inv (β : ℝ) (hβ : 1 < β) : ∀ n : ℕ,
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
      (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  intro n
  induction n with
  | zero =>
    constructor
    · show β ^ 2 - 0 = 2 ^ 0 * β ^ 2
      ring
    · show (1 : ℝ) - 0 = 2 ^ 0 * 1 ^ 2
      ring
  | succ n ih =>
    obtain ⟨hu, hv⟩ := ih
    obtain ⟨ha, hb⟩ := agm_pos β hβ n
    have hsqrt : Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2))
        = 2 ^ n * ((agm β n).1 * (agm β n).2) := by
      rw [hu, hv]
      have e : 2 ^ n * (agm β n).1 ^ 2 * (2 ^ n * (agm β n).2 ^ 2)
          = (2 ^ n * ((agm β n).1 * (agm β n).2)) ^ 2 := by ring
      rw [e, Real.sqrt_sq (mul_nonneg (by positivity) (mul_pos ha hb).le)]
    have hsq : Real.sqrt ((agm β n).1 * (agm β n).2) ^ 2 = (agm β n).1 * (agm β n).2 :=
      Real.sq_sqrt (mul_pos ha hb).le
    constructor
    · show ((magm β n).1 + (magm β n).2.1) / 2 - ((magm β n).2.2
          - Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)))
        = 2 ^ (n + 1) * (((agm β n).1 + (agm β n).2) / 2) ^ 2
      rw [hsqrt]
      linear_combination (1 / 2 : ℝ) * hu + (1 / 2 : ℝ) * hv
    · show ((magm β n).2.2
          + Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)))
          - ((magm β n).2.2
            - Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)))
        = 2 ^ (n + 1) * Real.sqrt ((agm β n).1 * (agm β n).2) ^ 2
      rw [hsqrt, hsq]
      ring

end MO130638

open OMA.S_mo_130638 in
theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero =>
    show β ^ 2 = β ^ 2 - ∑ m ∈ Finset.range 0, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2)
    rw [Finset.sum_range_zero, sub_zero]
  | succ n ih =>
    obtain ⟨hu, hv⟩ := MO130638.inv β hβ n
    rw [Finset.sum_range_succ]
    show ((magm β n).1 + (magm β n).2.1) / 2
      = β ^ 2 - (∑ m ∈ Finset.range n, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2)
        + 2 ^ n * (((agm β n).1 ^ 2 - (agm β n).2 ^ 2) / 2))
    linear_combination ih - (1 / 2 : ℝ) * hu + (1 / 2 : ℝ) * hv
