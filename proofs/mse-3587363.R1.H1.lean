import OMAReductions.R_mse_3587363_R1

theorem OMA.solution : OMA.R_mse_3587363_R1.H1 := by
  intro n k a b p hb heq hp hpk hnp2 h2p
  have hp0 := hp.pos
  have h2 : p ^ 2 ∣ n.factorial := by
    refine Dvd.dvd.trans ?_ (Nat.factorial_dvd_factorial h2p)
    rw [← Nat.mul_factorial_pred (n := 2 * p) (by omega), sq]
    exact mul_dvd_mul (dvd_mul_left p 2) (Nat.dvd_factorial hp0 (by omega))
  have hpa : p ∣ a := hp.dvd_of_dvd_pow (n := b) (by
    rw [← heq]; exact dvd_add ((dvd_pow_self p two_ne_zero).trans h2) hpk)
  have h3 : p ^ 2 ∣ n.factorial + k := by
    rw [heq]; exact (Nat.pow_dvd_pow p hb).trans (pow_dvd_pow_of_dvd hpa b)
  exact hnp2 ((Nat.dvd_add_right h2).mp h3)
