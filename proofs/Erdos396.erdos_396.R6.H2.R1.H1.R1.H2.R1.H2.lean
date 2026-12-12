import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1
import Mathlib

open Finset Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1.H2 := by
  intro M s hM hs
  refine ⟨4 * s, by omega, M, fun T hT n hn hnT => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hprod : (∏ q ∈ ((range (nthRoot s T + 1)).filter fun q =>
      q.Prime ∧ nthRoot (2 * s) T < q ∧ q ∣ n), q) ∣ n :=
    Finset.prod_primes_dvd n (fun q hq => (mem_filter.mp hq).2.1.prime)
      (fun q hq => (mem_filter.mp hq).2.2.2)
  have hle := Nat.le_of_dvd hn hprod
  have hlow := Finset.pow_card_le_prod ((range (nthRoot s T + 1)).filter fun q =>
      q.Prime ∧ nthRoot (2 * s) T < q ∧ q ∣ n) (fun q => q) (nthRoot (2 * s) T + 1)
      (fun q hq => (mem_filter.mp hq).2.2.1)
  have hT2 : T < (nthRoot (2 * s) T + 1) ^ (2 * s) := lt_pow_nthRoot_add_one (by omega) T
  have hmono : (nthRoot (2 * s) T + 1) ^ (4 * s) ≤ (nthRoot (2 * s) T + 1) ^
      ((range (nthRoot s T + 1)).filter fun q =>
        q.Prime ∧ nthRoot (2 * s) T < q ∧ q ∣ n).card :=
    Nat.pow_le_pow_right (by omega) hcon.le
  have hsq : (nthRoot (2 * s) T + 1) ^ (4 * s) =
      (nthRoot (2 * s) T + 1) ^ (2 * s) * (nthRoot (2 * s) T + 1) ^ (2 * s) := by
    rw [← pow_add]; congr 1; omega
  have hTT : T * T < (nthRoot (2 * s) T + 1) ^ (2 * s) * (nthRoot (2 * s) T + 1) ^ (2 * s) :=
    Nat.mul_self_lt_mul_self hT2
  have hMT : M * T ≤ T * T := Nat.mul_le_mul_right T hT
  omega
