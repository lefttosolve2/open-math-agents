import OMAReductions.R_oeis_a375215_R1
import Mathlib

/-!
# Proof of `oeis-a375215.R1.H1`

Write `n = 2^k m` with `m` odd. If `m > 1`, then with `x = p1^(2^k)`, `y = p2^(2^k)` (both at least
`2`) we get `x + y ∣ x^m + y^m = p3`, and `4 ≤ x + y < x^m + y^m`, contradicting primality of `p3`.
-/

theorem OMA.solution : OMA.R_oeis_a375215_R1.H1 := by
  rintro n hn ⟨⟨p1, p2, p3⟩, h1, h2, h3, heq⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  by_cases hm1 : m = 1
  · exact ⟨k, by simp [hm1]⟩
  · exfalso
    have hm2 : 1 < m := by
      rcases hm with ⟨t, rfl⟩
      omega
    have hk : 2 ^ k ≠ 0 := by positivity
    have hx : 2 ≤ p1 ^ (2 ^ k) := le_trans h1.two_le (Nat.le_self_pow hk _)
    have hy : 2 ≤ p2 ^ (2 ^ k) := le_trans h2.two_le (Nat.le_self_pow hk _)
    have hd := Odd.nat_add_dvd_pow_add_pow (p1 ^ (2 ^ k)) (p2 ^ (2 ^ k)) hm
    have heq' : (p1 ^ (2 ^ k)) ^ m + (p2 ^ (2 ^ k)) ^ m = p3 := by
      rw [← pow_mul, ← pow_mul]
      exact heq
    rw [heq'] at hd
    rcases (Nat.dvd_prime h3).1 hd with h | h
    · omega
    · have hxm : p1 ^ (2 ^ k) < (p1 ^ (2 ^ k)) ^ m := by
        calc p1 ^ (2 ^ k) = (p1 ^ (2 ^ k)) ^ 1 := (pow_one _).symm
          _ < (p1 ^ (2 ^ k)) ^ m := Nat.pow_lt_pow_right (by omega) hm2
      have hym : p2 ^ (2 ^ k) ≤ (p2 ^ (2 ^ k)) ^ m := Nat.le_self_pow (by omega) _
      linarith
