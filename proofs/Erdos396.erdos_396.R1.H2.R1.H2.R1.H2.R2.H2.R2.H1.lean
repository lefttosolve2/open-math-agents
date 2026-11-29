import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H1`

For every `i < 18`, `(2431 * 18!) / (i + 1)` is at least `19` and is divisible by every prime
`q ≤ 17`: primes `q ∈ {11, 13, 17}` divide `2431`, while primes `q ∈ {2, 3, 5, 7}` satisfy
`q * (i + 1) ∣ 210 * lcm(1..18) ∣ 18!`.
-/

private lemma fact18_eq : Nat.factorial 18 = 6402373705728000 := by
  decide

private lemma dvd_lcm18 {i : ℕ} (hi : i < 18) : i + 1 ∣ 12252240 := by
  interval_cases i <;> decide

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro i hi
  constructor
  · rw [fact18_eq]
    have hmul : 19 * (i + 1) ≤ 2431 * 6402373705728000 := by omega
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr hmul
  · intro q hq hq17
    apply Nat.dvd_div_of_mul_dvd
    rw [mul_comm]
    by_cases hq7 : q ≤ 7
    · have hq210 : q ∣ 210 := by
        interval_cases q <;> first | decide | (exfalso; revert hq; decide)
      have h1 : q * (i + 1) ∣ 210 * 12252240 := Nat.mul_dvd_mul hq210 (dvd_lcm18 hi)
      have h2 : 210 * 12252240 ∣ Nat.factorial 18 := by rw [fact18_eq]; decide
      exact (h1.trans h2).trans (dvd_mul_left _ 2431)
    · have hq2431 : q ∣ 2431 := by
        interval_cases q <;> first | decide | (exfalso; revert hq; decide)
      exact Nat.mul_dvd_mul hq2431 (Nat.dvd_factorial (Nat.succ_pos i) (by omega))

