import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1
-- Credit: @ChristFollower873461
-- H2 := ∀ n L : ℕ, L ≤ n → L.factorial ^ 2 ∣ n+1 →     Nat.Coprime (n.choose L) L.factorial

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L hL h
  suffices ∀ k ≤ L, (n.choose k).Coprime L.factorial from this L le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have d := Nat.dvd_factorial (Nat.succ_pos k) hk
    obtain ⟨q,hq⟩ := (show (k+1)*L.factorial ∣ n+1 from
      (mul_dvd_mul_right d L.factorial).trans (by simpa [pow_two] using h))
    have hpos : 0 < L.factorial*q := by
      by_contra! hz
      rw [Nat.mul_assoc, Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hq
      omega
    have he : n-k = (L.factorial*q-1)*(k+1) := by
      have := Nat.sub_add_cancel (show 1 ≤ L.factorial*q by omega)
      nlinarith [Nat.sub_add_cancel (show k ≤ n by omega)]
    have eq := Nat.choose_succ_right_eq n k
    rw [he, ← Nat.mul_assoc] at eq
    rw [Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) eq]
    apply (ih (by omega)).mul_left
    exact Nat.Coprime.coprime_dvd_right (dvd_mul_right L.factorial q)
      ((Nat.coprime_self_sub_left hpos).mpr (Nat.coprime_one_left _))


