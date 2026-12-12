import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1.H2 := by
  intro m p hm hp hlt
  have hterm : ∀ k, k < 9 → ¬ p ∣ m - k := by
    intro k hk hd
    have hpos : 0 < m - k := by omega
    have hle : p ≤ m - k := Nat.le_of_dvd hpos hd
    omega
  have h0 : ¬ p ∣ m.descFactorial 0 := by
    rw [Nat.descFactorial_zero]
    exact hp.not_dvd_one
  have step : ∀ k, k < 9 → ¬ p ∣ m.descFactorial k → ¬ p ∣ m.descFactorial (k + 1) := by
    intro k hk ih
    rw [Nat.descFactorial_succ]
    exact hp.not_dvd_mul (hterm k hk) ih
  have h9 : ¬ p ∣ m.descFactorial 9 :=
    step 8 (by decide) (step 7 (by decide) (step 6 (by decide) (step 5 (by decide)
      (step 4 (by decide) (step 3 (by decide) (step 2 (by decide) (step 1 (by decide)
        (step 0 (by decide) h0))))))))
  exact Nat.factorization_eq_zero_of_not_dvd h9
