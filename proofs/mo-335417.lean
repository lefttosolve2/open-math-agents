import OMAStatements.S_mo_335417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next
  dsimp
  let D : ℤ := ∑ i, (x i * y (next i) - y i * x (next i))
  constructor
  · refine ⟨|D|, ?_⟩
    change (|((D : ℤ))| : ℚ) / 2 = ((|D| : ℤ) : ℚ) / 2
    simp
  · intro h
    have h' : (3 : ℚ) * (|∑ i, (x i * y (next i) - y i * x (next i))| : ℚ) = 2 := by
      norm_num [D] at *
      grind
    have hi : 3 * |∑ i, (x i * y (next i) - y i * x (next i))| = 2 := by
      exact_mod_cast h'
    have hn : 0 ≤ |∑ i, (x i * y (next i) - y i * x (next i))| := abs_nonneg _
    omega
