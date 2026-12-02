import OMAStatements.S_mo_439282
import Mathlib.Data.Nat.Choose.Sum

open Finset Nat

theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ hδ N a b
  have h (n : ℕ) :
      (⇑δ)^[n] (a * b) =
        ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑δ)^[ij.1] a * (⇑δ)^[ij.2] b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_antidiagonal_choose_succ_nsmul
        (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b) n]
      simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hδ,
        nsmul_add, sum_add_distrib]
      rw [add_comm, add_right_inj]
      refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
      rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
  rw [h N]
  exact sum_antidiagonal_eq_sum_range_succ
    (fun i j => N.choose i • ((⇑δ)^[i] a * (⇑δ)^[j] b)) N
