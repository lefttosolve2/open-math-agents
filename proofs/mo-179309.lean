import OMAStatements.S_mo_179309
import Mathlib

/-!
For the first claim give message zero the mass `1 - ε` and each of the other `n + 1` messages the
mass `ε / (n + 1)`: all masses are positive, they sum to `1`, and the mass outside message zero is
exactly `ε`. For the second claim the sum of `n + 1` numbers bounded by `ε` is at most
`(n + 1) * ε`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  constructor
  · intro n ε hε hε1
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : ∑ _x : Fin (n + 1), ε / ((n : ℝ) + 1) = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    refine ⟨fun i => if i = 0 then 1 - ε else ε / ((n : ℝ) + 1), ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simp only [hi, if_true]
        linarith
      · simp only [hi, if_false]
        positivity
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_true, if_false]
      linarith [key]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_true, if_false]
      linarith [key]
  · intro n err ε h
    have hs : ∑ i, err i ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ => h i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs
    rw [div_le_iff₀ (by positivity)]
    linarith
