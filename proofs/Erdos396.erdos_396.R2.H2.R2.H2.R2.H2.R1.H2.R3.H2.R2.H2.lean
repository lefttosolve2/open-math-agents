import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2
-- Credit: @Whiteoak789
-- H2 := ∀ p n i : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i →     p ∣ ((n - i) / p).centralBinom → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp hi hin hdvd hcb
  obtain ⟨m, hm⟩ := hdvd
  have hpos : 0 < p := hp.pos
  have hdiv : (n - i) / p = m := by
    rw [hm]; exact Nat.mul_div_cancel_left m hpos
  rw [hdiv] at hcb
  haveI : Fact p.Prime := ⟨hp⟩
  have hn : n = i + p * m := by omega
  have h2n : 2 * n = 2 * i + p * (2 * m) := by rw [hn]; ring
  have hi' : i < p := by omega
  have e1 : 2 * n % p = 2 * i := by
    rw [h2n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have e2 : n % p = i := by
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
  have e3 : 2 * n / p = 2 * m := by
    rw [h2n, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
  have e4 : n / p = m := by
    rw [hn, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi', zero_add]
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * n) n p _
  rw [e1, e2, e3, e4] at h
  rw [Nat.centralBinom_eq_two_mul_choose] at hcb ⊢
  have hr : p ∣ (2 * i).choose i * (2 * m).choose m := Dvd.dvd.mul_left hcb _
  rw [Nat.dvd_iff_mod_eq_zero] at hr ⊢
  rw [h]; exact hr
