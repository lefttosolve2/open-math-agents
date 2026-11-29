import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro t p hp hodd hd
  letI : Fact p.Prime := ⟨hp⟩
  have hle : 2^(t+1) ≤ 2^(2*t+1) + 1 := by
    have h : (2:ℕ)^(t+1) ≤ 2^(2*t+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_sub hle] at hz
  push_cast at hz
  let x := (2 : ZMod p)^(2*t+1)
  let y := (2 : ZMod p)^(t+1)
  change x + 1 - y = 0 at hz
  have hy : y^2 = 2*x := by
    dsimp [y,x]
    rw [← pow_mul, show (t+1)*2 = (2*t+1)+1 by omega, pow_succ]
    ring
  have hs : x^2 = -1 := by
    linear_combination (x+1+y)*hz + hy
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro he
    have h : (2 : ZMod p) = 0 := by linear_combination -he
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have ho : orderOf x = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · simpa [hs] using hn
    · change x^(2*2) = 1
      rw [pow_mul, hs]
      norm_num
  dsimp [x] at ho
  rw [orderOf_pow' _ (by omega)] at ho
  refine ⟨_, Nat.gcd_dvd_right (orderOf (2 : ZMod p)) (2*t+1), ?_⟩
  rw [← ho, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
