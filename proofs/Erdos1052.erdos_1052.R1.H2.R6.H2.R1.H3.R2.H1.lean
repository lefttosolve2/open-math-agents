import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2.H1 := by
  intro q r e hq hodd he
  letI : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := r
  have hit (j : ℕ) : q ∣ 1 + r ^ j ↔ x ^ j = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change 1 + x ^ j = 0 ↔ x ^ j = -1
    constructor <;> intro h <;> linear_combination h
  have nozero : ¬ q ∣ 1 + r ^ 0 := by
    simp only [pow_zero, one_add_one_eq_two]
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have en : e ≠ 0 := fun h => nozero (h ▸ he)
  have xe := (hit e).mp he
  have xn : x ≠ 0 := by
    intro h
    simp [h, zero_pow en] at xe
  let m := orderOf x
  have mf : m ∣ q - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xn)
  have mp : 0 < m := Nat.pos_of_dvd_of_pos mf (by have := hq.two_le; omega)
  let d := e % m
  have small : d < m := Nat.mod_lt _ mp
  have xd : x ^ d = -1 := (pow_mod_orderOf x e).trans xe
  have positive (j : ℕ) (hj : x ^ j = -1) : 0 < j := by
    by_contra! hz
    exact nozero ((hit 0).mpr ((Nat.eq_zero_of_le_zero hz) ▸ hj))
  have twice (j : ℕ) (hj : x ^ j = -1) : m ∣ 2 * j := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hj]
    norm_num
  obtain ⟨a, ha⟩ := twice d xd
  have eq : 2 * d = m := by
    have dp := positive d xd
    rcases a with _ | a
    · simp at ha
      omega
    rcases a with _ | a
    · simpa using ha
    simp only [Nat.mul_succ] at ha
    omega
  refine ⟨d, eq ▸ mf, (hit d).mpr xd, ?_, e / m, ?_⟩
  · intro j hj h
    have xj := (hit j).mp h
    have bound := Nat.le_of_dvd (show 0 < 2 * j by have := positive j xj; omega) (twice j xj)
    omega
  · calc
      e = d + m * (e / m) := (Nat.mod_add_div e m).symm
      _ = d * (2 * (e / m) + 1) := by
        conv_lhs => arg 2; arg 1; rw [← eq]
        ring
