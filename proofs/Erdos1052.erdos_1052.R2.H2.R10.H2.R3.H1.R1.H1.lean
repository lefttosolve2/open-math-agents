import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R10.H2.R3.H1.R1.H1`:
a prime divisor of `2 ^ a + 1` cannot be congruent to `7 (mod 8)`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1.H1 := by
  intro a p hp hdvd
  by_contra hgt
  have h3 : 3 ≤ (1 + p).factorization 2 := by omega
  have h8 : 8 ∣ 1 + p := by
    have hpow : 2 ^ 3 ∣ 1 + p := (Nat.pow_dvd_pow 2 h3).trans (Nat.ordProj_dvd (1 + p) 2)
    simpa using hpow
  have hp8 : p % 8 = 7 := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp8)
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    omega
  have hx_ne0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx
    exact h2_ne0 hx
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
  have hhalf_eq : 2 * ((p - 1) / 2) = p - 1 := by omega
  have h2pow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have hsq : (2 : ZMod p) = x ^ 2 := by rw [sq]; exact hx
    rw [hsq, ← pow_mul, hhalf_eq, hflt]
  have h2a : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hneg1 : (-1 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    calc
      (-1 : ZMod p) ^ ((p - 1) / 2) = ((2 : ZMod p) ^ a) ^ ((p - 1) / 2) := by rw [h2a]
      _ = ((2 : ZMod p) ^ ((p - 1) / 2)) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 ^ a := by rw [h2pow]
      _ = 1 := one_pow a
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [hodd.neg_one_pow] at hneg1
  have h2z : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = -1 + 1 := by rw [hneg1]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  exact h2_ne0 h2z
