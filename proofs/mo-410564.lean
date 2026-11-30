import OMAStatements.S_mo_410564

-- Problem: MO 410564, the printed converse Ruzsa-distance estimate (Tao-Vu Ex. 2.3.16) is false.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)
-- Witness: A = B = {0, 1, 3} in ℤ has |A - A| = 7 > 6 = |A + A|, so log (7/3) ≤ log 2 would be needed.

open Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410564.main) := by
  intro h
  have key := h ℤ ({0, 1, 3} : Finset ℤ) {0, 1, 3} ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 : (({0, 1, 3} : Finset ℤ) - {0, 1, 3}).card = 7 := by decide
  have h2 : ((({0, 1, 3} : Finset ℤ) ∪ {0, 1, 3}) + (({0, 1, 3} : Finset ℤ) ∪ {0, 1, 3})).card = 6 := by
    decide
  have h3 : (({0, 1, 3} : Finset ℤ) ∪ {0, 1, 3}).card = 3 := by decide
  have h4 : (({0, 1, 3} : Finset ℤ)).card = 3 := by decide
  rw [h1, h2, h3, h4] at key
  have hs : Real.sqrt ((3 : ℕ) * (3 : ℕ)) = 3 := by
    push_cast
    exact Real.sqrt_mul_self (by norm_num)
  rw [hs] at key
  have h7 : ((7 : ℕ) : ℝ) / 3 = 7 / 3 := by norm_num
  have h6 : ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 := by norm_num
  have h33 : ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [h7, h6, h33, Real.log_one] at key
  have hlt : Real.log 2 < Real.log (7 / 3) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith
