import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R2

/-! A repeated divisor in the doubling sequence gives a composite term. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R2.H2 := by
  rintro b q hb hq hodd ⟨j, hj⟩
  have htwo := hq.two_le
  let d := q - 1
  have hd : 0 < d := by dsimp [d]; omega
  have cop : Nat.Coprime 2 q :=
    (hq.coprime_iff_not_dvd.mpr (fun h => hodd
      ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).symm
  have period : 2 ^ d ≡ 1 [MOD q] := by
    simpa [d, Nat.totient_prime hq] using Nat.ModEq.pow_totient cop
  let r := j % d
  have hr : r < d := Nat.mod_lt _ hd
  have reduce : 2 ^ j ≡ 2 ^ r [MOD q] := by
    have split : j = r + d * (j / d) := (Nat.mod_add_div j d).symm
    calc
      2 ^ j = 2 ^ r * (2 ^ d) ^ (j / d) := by
        conv_lhs => rw [split, pow_add, pow_mul]
      _ ≡ 2 ^ r * 1 ^ (j / d) [MOD q] := (period.pow _).mul_left _
      _ = _ := by simp
  have repeatPow : 2 ^ (r + d) ≡ 2 ^ r [MOD q] := by
    simpa [pow_add] using period.mul_left (2 ^ r)
  have same := ((reduce.trans repeatPow.symm).mul_right b).add_left 1
  have divides : q ∣ 1 + 2 ^ (r + d) * b := by
    exact Nat.dvd_of_mod_eq_zero (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr hj))
  refine ⟨r + d, by dsimp [d] at *; omega, ?_⟩
  intro prime
  have eq := (Nat.prime_dvd_prime_iff_eq hq prime).mp divides
  have growth : r + d < 2 ^ (r + d) := Nat.lt_two_pow_self
  have lower := Nat.le_mul_of_pos_right (2 ^ (r + d)) hb
  dsimp [d] at *
  omega
