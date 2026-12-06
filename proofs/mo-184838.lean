import OMAStatements.S_mo_184838
import Mathlib

open OMA.S_mo_184838 in
theorem OMA.len_step (m : ℕ) : (seqs (m+1)).length = (seqs m).length * (choices (m+1)).length := by
  rw [seqs, List.length_flatMap]
  simp [List.sum_replicate, List.map_const', mul_comm]

open OMA.S_mo_184838 in
theorem OMA.len_choices (i : ℕ) (h : i ≠ 1) : (choices i).length = i / 2 := by
  simp [choices, h]

open OMA.S_mo_184838 in
theorem OMA.solution : type_of% @OMA.S_mo_184838.main := by
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero => decide
    | succ k ih =>
      have h1 : (seqs (2 * (k+1) + 1)).length = (seqs (2*k+2)).length * (k+1) := by
        rw [show 2 * (k+1) + 1 = (2*k+2) + 1 by ring, OMA.len_step, OMA.len_choices _ (by omega)]
        congr 1; omega
      have h2 : (seqs (2 * (k+1) + 2)).length = (seqs (2*(k+1)+1)).length * (k+2) := by
        rw [show 2 * (k+1) + 2 = (2*(k+1)+1) + 1 by ring, OMA.len_step, OMA.len_choices _ (by omega)]
        congr 1; omega
      have e1 : (seqs (2 * (k+1) + 1)).length = (k+1).factorial ^ 2 := by
        rw [h1, ih.2, Nat.factorial_succ k]; ring
      refine ⟨e1, ?_⟩
      rw [h2, e1, Nat.factorial_succ (k+1)]; ring
  · set_option maxRecDepth 100000 in decide +kernel
