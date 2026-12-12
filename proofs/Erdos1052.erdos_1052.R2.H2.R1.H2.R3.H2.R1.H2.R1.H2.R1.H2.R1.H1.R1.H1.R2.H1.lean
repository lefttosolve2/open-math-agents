import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1: x+1 divides x^m+1 with a cofactor above 1, so the prime r forces B = x+1; a proper odd divisor u of m would split r as (x^u+1)/(x+1) times (x^m+1)/(x^u+1)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro x B r m hx hm hodd hB hBr hr
  have hpowlt : ∀ u v : ℕ, u < v → x ^ u < x ^ v := fun u v h => Nat.pow_lt_pow_right (by omega) h
  obtain ⟨c, hc⟩ := hB
  have hd0 : x + 1 ∣ x ^ m + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow x 1 hodd
    rwa [one_pow] at h
  obtain ⟨Q, hQ⟩ := hd0
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, zero_mul] at hc
      omega
    · exact h
  have hrQ : r = c * Q := by
    have h : B * r = B * (c * Q) := by rw [hBr, hQ, hc, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hB0 h
  have hQ1 : Q ≠ 1 := by
    intro h
    rw [h, mul_one] at hQ
    have h1 := hpowlt 1 m (by omega)
    rw [pow_one] at h1
    omega
  have hc1 : c = 1 := by
    have hcd : c ∣ r := ⟨Q, hrQ⟩
    rcases (Nat.dvd_prime hr).mp hcd with h | h
    · exact h
    · exfalso
      rw [h] at hrQ
      have h2 : r * 1 = r * Q := by rw [mul_one]; exact hrQ
      exact hQ1 (Nat.eq_of_mul_eq_mul_left hr.pos h2).symm
  have hBx : B = x + 1 := by rw [hc, hc1, mul_one]
  refine ⟨hBx, ?_⟩
  have hBr' : (x + 1) * r = x ^ m + 1 := by rw [← hBx]; exact hBr
  by_contra hnp
  obtain ⟨u, hum, hu2, hult⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  obtain ⟨v, hv⟩ := hum
  have huodd : Odd u := by
    rw [hv] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hvodd : Odd v := by
    rw [hv] at hodd
    exact (Nat.odd_mul.mp hodd).2
  have hd1 : x + 1 ∣ x ^ u + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow x 1 huodd
    rwa [one_pow] at h
  have hd2 : x ^ u + 1 ∣ x ^ m + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (x ^ u) 1 hvodd
    rwa [one_pow, ← pow_mul, ← hv] at h
  obtain ⟨s, hs⟩ := hd1
  obtain ⟨t, ht⟩ := hd2
  have hrst : r = s * t := by
    have h : (x + 1) * r = (x + 1) * (s * t) := by rw [hBr', ht, hs, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, mul_one] at hs
    have h1 := hpowlt 1 u (by omega)
    rw [pow_one] at h1
    omega
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, mul_one] at ht
    have h1 := hpowlt u m hult
    omega
  have hsd : s ∣ r := ⟨t, hrst⟩
  rcases (Nat.dvd_prime hr).mp hsd with h | h
  · exact hs1 h
  · rw [h] at hrst
    have h2 : r * 1 = r * t := by rw [mul_one]; exact hrst
    exact ht1 (Nat.eq_of_mul_eq_mul_left hr.pos h2).symm
