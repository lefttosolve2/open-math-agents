import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R5
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R5.H1`

Writing `n.descFactorial (k + 1) = ∏ i ∈ range (k + 1), (n - i)`, primality of `p` yields
an index `i ≤ k` with `p ∣ n - i`. Setting `q = (n - i) / p`, we have `n = p * q + i` with
`i < p`, so `n / p = q` and hence `n / p ^ (r + 1) = q / p ^ r`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5.H1 := by
  intro n k p hp hkn h2k hpdvd
  rw [Nat.descFactorial_eq_prod_range] at hpdvd
  obtain ⟨i, hi_mem, hpni⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpdvd
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi_mem)
  refine ⟨i, hik, hpni, fun r => ?_⟩
  set q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hpni
  have hn_eq : n = p * q + i := by omega
  have hdiv_p : n / p = q := by
    rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : i < p), add_zero]
  have hdiv_pow : n / p ^ (r + 1) = q / p ^ r := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
  rw [hdiv_pow]

