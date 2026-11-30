import OMAStatements.S_mo_198982
import Mathlib

namespace OMA.P198982

open OMA.S_mo_198982

theorem front : ∀ n : ℕ, (rule90^[n] single) (n : ℤ) = true ∧
    ∀ i : ℤ, (n : ℤ) < i → (rule90^[n] single) i = false := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [single], fun i hi => ?_⟩
    simp only [Function.iterate_zero, id, single, decide_eq_false_iff_not]
    push_cast at hi
    omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [rule90]
      push_cast
      rw [show (n : ℤ) + 1 - 1 = n by ring, h1, h2 _ (by omega)]
      rfl
    · simp only [rule90]
      push_cast at hi
      rw [h2 _ (by omega), h2 _ (by omega)]
      rfl

end OMA.P198982

open OMA.S_mo_198982 in
theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn h
  have := (OMA.P198982.front n).1
  rw [h] at this
  simp only [single, decide_eq_true_eq] at this
  omega
