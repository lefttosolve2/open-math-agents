import OMAStatements.S_mo_184838
import Mathlib

open OMA.S_mo_184838

theorem OMA.mo184838_len_succ (n : ℕ) :
    (seqs (n + 1)).length = (seqs n).length * (choices (n + 1)).length := by
  rw [seqs, List.length_flatMap]
  simp

theorem OMA.mo184838_choices_len (i : ℕ) (h : i ≠ 1) : (choices i).length = i / 2 := by
  simp [choices, h]

theorem OMA.solution : type_of% @OMA.S_mo_184838.main := by
  refine ⟨?_, by decide +kernel⟩
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h3 : (seqs (2 * (k + 1) + 1)).length = (seqs (2 * k + 2)).length * (k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, OMA.mo184838_len_succ,
        OMA.mo184838_choices_len _ (by omega)]
      congr 1
      omega
    have h4 : (seqs (2 * (k + 1) + 2)).length = (seqs (2 * (k + 1) + 1)).length * (k + 2) := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, OMA.mo184838_len_succ,
        OMA.mo184838_choices_len _ (by omega)]
      congr 1
      omega
    have h3' : (seqs (2 * (k + 1) + 1)).length = ((k + 1).factorial) ^ 2 := by
      rw [h3, ih.2, Nat.factorial_succ k]
      ring
    refine ⟨h3', ?_⟩
    rw [h4, h3', Nat.factorial_succ (k + 1)]
    ring
