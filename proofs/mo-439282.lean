import OMAStatements.S_mo_439282
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

-- Problem: general Leibniz rule for a derivation (MathOverflow 439282)
-- Credit: @yhay81
-- Induction on N with Pascal's rule (Finset.sum_choose_succ_nsmul).

open OMA.S_mo_439282 Finset

theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ hδ N a b
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have key := Finset.sum_choose_succ_nsmul (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b) N
    rw [key, add_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [map_nsmul, hδ, ← Function.iterate_succ_apply' δ i a, ← Function.iterate_succ_apply' δ,
      smul_add, show (N - i).succ = 1 + N - i by omega, add_comm]
