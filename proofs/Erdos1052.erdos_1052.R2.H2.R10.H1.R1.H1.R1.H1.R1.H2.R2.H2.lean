import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2

/-! Periodicity of powers of two produces a proper multiple of the sieve prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  rintro p r hp hr hodd ⟨j, hj⟩
  let d := r - 1
  have hr2 := hr.two_le
  have hd : 0 < d := by dsimp [d]; omega
  have period : 2 ^ d ≡ 1 [MOD r] := by
    simpa [d, Nat.totient_prime hr] using Nat.ModEq.pow_totient hodd.coprime_two_left
  have reduce (k : ℕ) : 2 ^ (j % d + d * k) ≡ 2 ^ (j % d) [MOD r] := by
    rw [pow_add, pow_mul]
    simpa using (period.pow k).mul_left (2 ^ (j % d))
  have old := reduce (j / d)
  rw [Nat.mod_add_div] at old
  let i := j % d + d
  have same : 2 ^ i ≡ 2 ^ j [MOD r] :=
    (by simpa [i] using reduce 1 : 2 ^ i ≡ 2 ^ (j % d) [MOD r]).trans old.symm
  have divides := Nat.modEq_zero_iff_dvd.mp
    (((same.mul_right (p - 1)).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hj))
  have rem := Nat.mod_lt j hd
  have bound : i ≤ 2 * r := by dsimp [i, d] at *; omega
  refine ⟨i, bound, fun prime => ?_⟩
  have eq := (Nat.dvd_prime_two_le prime hr2).mp divides
  have growth : i < 2 ^ i := Nat.lt_two_pow_self
  have scale := Nat.mul_le_mul_left (2 ^ i) (show 1 ≤ p - 1 by omega)
  simp only [Nat.mul_one] at scale
  dsimp [i, d] at *
  omega
