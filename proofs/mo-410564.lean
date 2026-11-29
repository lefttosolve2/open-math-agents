/-
AI-assisted (Claude). Credit @timlantin.

mo-410564: the converse estimate of Tao and Vu, Exercise 2.3.16, is false as printed.

The counterexample is the one behind Gabe Conant's answer on MathOverflow
(https://mathoverflow.net/a/416033): with A = B the estimate reads |A - A| ≤ |A + A|,
and A = {0, 1, 3} in the integers has |A - A| = 7 and |A + A| = 6. The two half-log
terms vanish, and the estimate becomes log (7 / 3) ≤ log (6 / 3), which fails.
-/
import OMAStatements.S_mo_410564

open Pointwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410564.main) := by
  intro h
  have h1 := h ℤ ({0, 1, 3} : Finset ℤ) ({0, 1, 3} : Finset ℤ) (by decide) (by decide)
  have hd : (({0, 1, 3} : Finset ℤ) - ({0, 1, 3} : Finset ℤ)).card = 7 := by decide
  have hs : (({0, 1, 3} : Finset ℤ) + ({0, 1, 3} : Finset ℤ)).card = 6 := by decide
  have hc : ({0, 1, 3} : Finset ℤ).card = 3 := by decide
  rw [Finset.union_self, hd, hs, hc] at h1
  have hq : Real.sqrt (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = 3 := by
    rw [Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [hq] at h1
  have h3 : (((3 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [h3, Real.log_one] at h1
  have hlt : Real.log ((((6 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ)) < Real.log (((7 : ℕ) : ℝ) / 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith
