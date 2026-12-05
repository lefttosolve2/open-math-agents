import OMAStatements.S_mo_440451

/-!
Proof of `OMA.S_mo_440451.main`:
For distinct integers `a ≠ b`, `1 ≤ |(a : ℝ) - (b : ℝ)|` hence `(1/2 : ℝ) < |(a : ℝ) - (b : ℝ)|`,
and for every `a : ℤ`, `|((a + 1 : ℤ) : ℝ) - (a : ℝ)| = |(1 : ℝ)| = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  constructor
  · intro a b hab
    have hab_int : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    have hab_real : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      exact_mod_cast hab_int
    linarith
  · intro a
    push_cast
    norm_num
