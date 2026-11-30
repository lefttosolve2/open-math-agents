import OMAStatements.S_mo_362769
import Mathlib

-- Counterexample: bidder 0 has value 1, the others bid 10 and 2. Bidding 1 loses with δ = 2
-- (utility 1); bidding 5 still loses but raises δ to 5 (utility 5/2).

open OMA.S_mo_362769 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  intro h
  have := h 0 1 (by norm_num) ![1, 10, 2] (by intro j; fin_cases j <;> norm_num) 5 (by norm_num)
  have e5 : Function.update ![(1 : ℝ), 10, 2] 0 5 = ![5, 10, 2] := by
    ext j; fin_cases j <;> simp
  have e1 : Function.update ![(1 : ℝ), 10, 2] 0 1 = ![1, 10, 2] := by
    ext j; fin_cases j <;> simp
  rw [e5, e1] at this
  have w5 : ¬ Wins ![(5 : ℝ), 10, 2] 0 := by
    rintro ⟨-, h2⟩
    have := h2 1 (by decide)
    norm_num at this
  have w1 : ¬ Wins ![(1 : ℝ), 10, 2] 0 := by
    rintro ⟨-, h2⟩
    have := h2 1 (by decide)
    norm_num at this
  have a5 : ![(5 : ℝ), 10, 2] 2 = 2 := rfl
  have a1 : ![(1 : ℝ), 10, 2] 2 = 2 := rfl
  simp only [utility, if_neg w5, if_neg w1, secondBid] at this
  norm_num [a5, a1] at this
