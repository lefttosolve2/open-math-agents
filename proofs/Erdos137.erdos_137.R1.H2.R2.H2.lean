import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2
import Mathlib

/-!
# Erdős 137, step R1.H2.R2.H2: `2 ^ (e + 2) * a ^ 2 * b ^ 3` is powerful

A prime factor `p` of the product divides one of the three factors. If it divides
`2 ^ (e + 2)` then `p = 2` and `4 ∣ 2 ^ (e + 2)`. If it divides `a ^ 2` then `p ∣ a`,
so `p ^ 2 ∣ a ^ 2`. If it divides `b ^ 3` then `p ∣ b`, so `p ^ 2 ∣ b ^ 3`.
-/

theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H2_R2.H2 := by
  intro e a b
  unfold Nat.Powerful Nat.Full
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2 ^ (e + 2) * a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
    · have h2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h)
      subst h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _) _
    · have ha : p ∣ a := hpp.dvd_of_dvd_pow h
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd ha 2) _) _
  · have hb : p ∣ b := hpp.dvd_of_dvd_pow h
    have h3 : p ^ 2 ∣ b ^ 3 := (pow_dvd_pow_of_dvd hb 2).trans (pow_dvd_pow b (by norm_num))
    exact Dvd.dvd.mul_left h3 _
