import OMAStatements.S_mo_424040
import Mathlib

/-!
# Proof of mo-424040

Verifies the listed counts `1, 1, 1, 2, 3, 6, 11` of 321-avoiding
parity-alternating permutations for `n = 1, ..., 7` by evaluating `count n`
for each `n` separately with `decide +kernel`.
-/

namespace OMA.P_mo_424040

open OMA.S_mo_424040

private lemma c1 : count 1 = 1 := by decide +kernel
private lemma c2 : count 2 = 1 := by decide +kernel
private lemma c3 : count 3 = 1 := by decide +kernel
private lemma c4 : count 4 = 2 := by decide +kernel
private lemma c5 : count 5 = 3 := by decide +kernel
private lemma c6 : count 6 = 6 := by decide +kernel
private lemma c7 : count 7 = 11 := by decide +kernel

theorem main_proof :
    ∀ n ∈ Finset.Icc 1 7, count n = [1, 1, 1, 2, 3, 6, 11].getD (n - 1) 0 := by
  intro n hn
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have h7 : n ≤ 7 := (Finset.mem_Icc.mp hn).2
  interval_cases n
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

end OMA.P_mo_424040

theorem OMA.solution : type_of% @OMA.S_mo_424040.main := OMA.P_mo_424040.main_proof
