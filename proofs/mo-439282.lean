import OMAStatements.S_mo_439282
import Mathlib

-- mo-439282: induction on N with the Pascal rule for binomial sums.

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ hδ N a b
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have step : ∀ i ∈ range (N + 1),
        δ (N.choose i • ((⇑δ)^[i] a * (⇑δ)^[N - i] b)) =
          N.choose i • ((⇑δ)^[i] a * (⇑δ)^[N + 1 - i] b) +
            N.choose i • ((⇑δ)^[i + 1] a * (⇑δ)^[N - i] b) := by
      intro i hi
      have hi' : N + 1 - i = N - i + 1 := by simp at hi; omega
      rw [map_nsmul, hδ, smul_add, hi', Function.iterate_succ_apply',
        Function.iterate_succ_apply', add_comm]
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
    exact (Finset.sum_choose_succ_nsmul
      (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b) N).symm
