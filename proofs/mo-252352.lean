import OMAStatements.S_mo_252352
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  obtain ⟨q,hq,_,he⟩ := h 1 (X^2) (by decide)
    (by simp) (by simp [neg_sq]) (by simp [roots_X_pow])
  have hl := congrArg Polynomial.leadingCoeff he
  rw [leadingCoeff_mul, leadingCoeff_comp (by simp), hq, pow_one, leadingCoeff_neg,
    leadingCoeff_X] at hl
  simp only [leadingCoeff_pow, leadingCoeff_X, one_pow] at hl
  nlinarith [sq_nonneg q.leadingCoeff]
