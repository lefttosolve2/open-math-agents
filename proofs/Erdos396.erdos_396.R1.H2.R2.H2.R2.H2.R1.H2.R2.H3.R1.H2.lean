import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1

/-!
If `p ∣ n + 1` and `p ∣ n - i` with `i ≤ k < n`, then `p ∣ i + 1`, impossible for `0 < i + 1 ≤ k + 1 < p`.
So `p` does not divide `n - i` and its exponent there is zero.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro p k n i hp hkn hkp hik hdvd
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have h1 : p ∣ i + 1 := by
    have h2 : n - i + (i + 1) = n + 1 := by omega
    rw [← h2] at hdvd
    exact (Nat.dvd_add_right h).mp hdvd
  have := Nat.le_of_dvd (by omega) h1
  omega
