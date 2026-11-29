import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib.Data.Nat.Prime.Basic

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H3
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hdiv j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
  have hp0 : 0 < p := Nat.Prime.pos hp
  have hpj : 0 < p ^ j := Nat.pow_pos hp0
  have hdj : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hjL) hdiv
  obtain ⟨t, ht⟩ := hdj
  have htpos : 0 < t := by
    have hpos : 0 < p ^ j * t := by
      have : 0 < n + 1 := Nat.succ_pos n
      rwa [ht] at this
    exact Nat.pos_of_mul_pos_left hpos
  have ht1 : (t - 1) + 1 = t := by omega
  have h2 : p ^ j * t = p ^ j * (t - 1) + p ^ j := by
    calc
      p ^ j * t = p ^ j * ((t - 1) + 1) := by
        nth_rewrite 1 [← ht1]
        rfl
      _ = p ^ j * (t - 1) + p ^ j * 1 := Nat.mul_add _ _ _
      _ = p ^ j * (t - 1) + p ^ j := by rw [Nat.mul_one]
  have h3 : p ^ j = (p ^ j - 1) + 1 := by omega
  have hnEq : n = (p ^ j - 1) + p ^ j * (t - 1) := by
    have hsum : n + 1 = (p ^ j - 1) + 1 + p ^ j * (t - 1) := by
      calc
        n + 1 = p ^ j * t := ht
        _ = p ^ j * (t - 1) + p ^ j := h2
        _ = p ^ j * (t - 1) + ((p ^ j - 1) + 1) := by
          nth_rewrite 2 [h3]
          rfl
        _ = (p ^ j - 1) + 1 + p ^ j * (t - 1) := by omega
    omega
  have hlt : p ^ j - 1 < p ^ j := by omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hnEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have h2le : 2 ≤ p ^ j := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le hp
    have : p ≤ p ^ j := by
      simpa [Nat.pow_one] using Nat.pow_le_pow_right hp0 hj1
    exact le_trans hp2 this
  rw [hmod]
  omega
