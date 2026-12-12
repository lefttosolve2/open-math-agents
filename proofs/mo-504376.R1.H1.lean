import OMAReductions.R_mo_504376_R1

theorem OMA.solution : OMA.R_mo_504376_R1.H1 := by
  intro a b d ha hab hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hstep : (a + 1) * a ^ k ≤ b * b ^ k :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hab) (Nat.pow_le_pow_left hab.le k)
  have hgap : a ^ k ≤ b ^ (k + 1) - a ^ (k + 1) := by
    rw [pow_succ', pow_succ']
    rw [Nat.add_mul, one_mul] at hstep
    omega
  calc
    a ^ (k + 1) ≤ a ^ (k * 2) := Nat.pow_le_pow_right ha.le (by omega)
    _ = (a ^ k) ^ 2 := pow_mul a k 2
    _ ≤ (b ^ (k + 1) - a ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hgap 2
