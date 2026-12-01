import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R1.H2 := by
  intro x i p hp hi hpx hx
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    have hprev : p ∣ (x + i).centralBinom := ih (by omega)
    have hrec : (x + i + 1) * (x + i + 1).centralBinom =
        2 * (2 * (x + i) + 1) * (x + i).centralBinom := by
      have := Nat.succ_mul_centralBinom_succ (x + i)
      linarith
    have hdvd : p ∣ (x + i + 1) * (x + i + 1).centralBinom := by
      rw [hrec]
      exact dvd_mul_of_dvd_right hprev _
    have hndvd : ¬ p ∣ (x + i + 1) := by
      intro hdiv
      have h1 : p ∣ i + 1 := (Nat.dvd_add_right hpx).mp (by simpa [Nat.add_assoc] using hdiv)
      have hle := Nat.le_of_dvd (by omega) h1
      omega
    exact (hp.dvd_mul.mp hdvd).resolve_left hndvd
