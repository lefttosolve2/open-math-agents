import OMAStatements.S_oeis_a294973
import Mathlib

-- Problem: A294973
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original, elementary): from index 2 the partial quotients are periodic (3, 10, 3, 2), so
-- for each residue of m mod 4 the seven steps q(m+j+2) = c q(m+j+1) + q(m+j), j = 0..6, combine
-- linearly (explicit integer multipliers) into q(m+8) = 254 q(m+4) - q(m) (254 is the trace of the
-- period matrix, whose determinant is 1). The g.f. identity follows coefficientwise: the denominator
-- is 1 - 254 x^4 + x^8, coefficients n >= 8 vanish by the recurrence, n < 8 are checked directly.

open PowerSeries

namespace OMA.Oeis_a294973Proof
open OMA.S_oeis_a294973

lemma step (m : ℕ) : (q (m + 2) : ℤ) = (tailCoeff (m + 2) : ℤ) * q (m + 1) + q m := by
  rw [q]; push_cast; ring

lemma tcv (k s : ℕ) : tailCoeff (4 * k + s) = tailCoeff s := by
  unfold tailCoeff
  rw [show (4 * k + s) % 4 = s % 4 by omega]

lemma rec8_0 (k : ℕ) : (q (4 * k + 8) : ℤ) = 254 * q (4 * k + 4) - q (4 * k) := by
  have e0 : (q (4 * k + 2) : ℤ) = (10 : ℤ) * q (4 * k + 1) + q (4 * k) := by
    have h := step (4 * k)
    rw [show 4 * k + 2 = 4 * k + 2 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e1 : (q (4 * k + 3) : ℤ) = (3 : ℤ) * q (4 * k + 2) + q (4 * k + 1) := by
    have h := step (4 * k + 1)
    rw [show 4 * k + 1 + 2 = 4 * k + 3 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e2 : (q (4 * k + 4) : ℤ) = (2 : ℤ) * q (4 * k + 3) + q (4 * k + 2) := by
    have h := step (4 * k + 2)
    rw [show 4 * k + 2 + 2 = 4 * k + 4 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e3 : (q (4 * k + 5) : ℤ) = (3 : ℤ) * q (4 * k + 4) + q (4 * k + 3) := by
    have h := step (4 * k + 3)
    rw [show 4 * k + 3 + 2 = 4 * k + 5 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e4 : (q (4 * k + 6) : ℤ) = (10 : ℤ) * q (4 * k + 5) + q (4 * k + 4) := by
    have h := step (4 * k + 4)
    rw [show 4 * k + 4 + 2 = 4 * k + 6 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e5 : (q (4 * k + 7) : ℤ) = (3 : ℤ) * q (4 * k + 6) + q (4 * k + 5) := by
    have h := step (4 * k + 5)
    rw [show 4 * k + 5 + 2 = 4 * k + 7 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e6 : (q (4 * k + 8) : ℤ) = (2 : ℤ) * q (4 * k + 7) + q (4 * k + 6) := by
    have h := step (4 * k + 6)
    rw [show 4 * k + 6 + 2 = 4 * k + 8 by ring, tcv] at h
    simpa [tailCoeff] using h
  linear_combination (-1 : ℤ) * e0 + (10 : ℤ) * e1 + (-31 : ℤ) * e2 + (72 : ℤ) * e3 + (7 : ℤ) * e4 + (2 : ℤ) * e5 + (1 : ℤ) * e6

lemma rec8_1 (k : ℕ) : (q (4 * k + 9) : ℤ) = 254 * q (4 * k + 5) - q (4 * k + 1) := by
  have e0 : (q (4 * k + 3) : ℤ) = (3 : ℤ) * q (4 * k + 2) + q (4 * k + 1) := by
    have h := step (4 * k + 1)
    rw [show 4 * k + 1 + 2 = 4 * k + 3 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e1 : (q (4 * k + 4) : ℤ) = (2 : ℤ) * q (4 * k + 3) + q (4 * k + 2) := by
    have h := step (4 * k + 2)
    rw [show 4 * k + 2 + 2 = 4 * k + 4 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e2 : (q (4 * k + 5) : ℤ) = (3 : ℤ) * q (4 * k + 4) + q (4 * k + 3) := by
    have h := step (4 * k + 3)
    rw [show 4 * k + 3 + 2 = 4 * k + 5 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e3 : (q (4 * k + 6) : ℤ) = (10 : ℤ) * q (4 * k + 5) + q (4 * k + 4) := by
    have h := step (4 * k + 4)
    rw [show 4 * k + 4 + 2 = 4 * k + 6 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e4 : (q (4 * k + 7) : ℤ) = (3 : ℤ) * q (4 * k + 6) + q (4 * k + 5) := by
    have h := step (4 * k + 5)
    rw [show 4 * k + 5 + 2 = 4 * k + 7 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e5 : (q (4 * k + 8) : ℤ) = (2 : ℤ) * q (4 * k + 7) + q (4 * k + 6) := by
    have h := step (4 * k + 6)
    rw [show 4 * k + 6 + 2 = 4 * k + 8 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e6 : (q (4 * k + 9) : ℤ) = (3 : ℤ) * q (4 * k + 8) + q (4 * k + 7) := by
    have h := step (4 * k + 7)
    rw [show 4 * k + 7 + 2 = 4 * k + 9 by ring, tcv] at h
    simpa [tailCoeff] using h
  linear_combination (-1 : ℤ) * e0 + (3 : ℤ) * e1 + (-7 : ℤ) * e2 + (24 : ℤ) * e3 + (7 : ℤ) * e4 + (3 : ℤ) * e5 + (1 : ℤ) * e6

lemma rec8_2 (k : ℕ) : (q (4 * k + 10) : ℤ) = 254 * q (4 * k + 6) - q (4 * k + 2) := by
  have e0 : (q (4 * k + 4) : ℤ) = (2 : ℤ) * q (4 * k + 3) + q (4 * k + 2) := by
    have h := step (4 * k + 2)
    rw [show 4 * k + 2 + 2 = 4 * k + 4 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e1 : (q (4 * k + 5) : ℤ) = (3 : ℤ) * q (4 * k + 4) + q (4 * k + 3) := by
    have h := step (4 * k + 3)
    rw [show 4 * k + 3 + 2 = 4 * k + 5 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e2 : (q (4 * k + 6) : ℤ) = (10 : ℤ) * q (4 * k + 5) + q (4 * k + 4) := by
    have h := step (4 * k + 4)
    rw [show 4 * k + 4 + 2 = 4 * k + 6 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e3 : (q (4 * k + 7) : ℤ) = (3 : ℤ) * q (4 * k + 6) + q (4 * k + 5) := by
    have h := step (4 * k + 5)
    rw [show 4 * k + 5 + 2 = 4 * k + 7 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e4 : (q (4 * k + 8) : ℤ) = (2 : ℤ) * q (4 * k + 7) + q (4 * k + 6) := by
    have h := step (4 * k + 6)
    rw [show 4 * k + 6 + 2 = 4 * k + 8 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e5 : (q (4 * k + 9) : ℤ) = (3 : ℤ) * q (4 * k + 8) + q (4 * k + 7) := by
    have h := step (4 * k + 7)
    rw [show 4 * k + 7 + 2 = 4 * k + 9 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e6 : (q (4 * k + 10) : ℤ) = (10 : ℤ) * q (4 * k + 9) + q (4 * k + 8) := by
    have h := step (4 * k + 8)
    rw [show 4 * k + 8 + 2 = 4 * k + 10 by ring, tcv] at h
    simpa [tailCoeff] using h
  linear_combination (-1 : ℤ) * e0 + (2 : ℤ) * e1 + (-7 : ℤ) * e2 + (72 : ℤ) * e3 + (31 : ℤ) * e4 + (10 : ℤ) * e5 + (1 : ℤ) * e6

lemma rec8_3 (k : ℕ) : (q (4 * k + 11) : ℤ) = 254 * q (4 * k + 7) - q (4 * k + 3) := by
  have e0 : (q (4 * k + 5) : ℤ) = (3 : ℤ) * q (4 * k + 4) + q (4 * k + 3) := by
    have h := step (4 * k + 3)
    rw [show 4 * k + 3 + 2 = 4 * k + 5 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e1 : (q (4 * k + 6) : ℤ) = (10 : ℤ) * q (4 * k + 5) + q (4 * k + 4) := by
    have h := step (4 * k + 4)
    rw [show 4 * k + 4 + 2 = 4 * k + 6 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e2 : (q (4 * k + 7) : ℤ) = (3 : ℤ) * q (4 * k + 6) + q (4 * k + 5) := by
    have h := step (4 * k + 5)
    rw [show 4 * k + 5 + 2 = 4 * k + 7 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e3 : (q (4 * k + 8) : ℤ) = (2 : ℤ) * q (4 * k + 7) + q (4 * k + 6) := by
    have h := step (4 * k + 6)
    rw [show 4 * k + 6 + 2 = 4 * k + 8 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e4 : (q (4 * k + 9) : ℤ) = (3 : ℤ) * q (4 * k + 8) + q (4 * k + 7) := by
    have h := step (4 * k + 7)
    rw [show 4 * k + 7 + 2 = 4 * k + 9 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e5 : (q (4 * k + 10) : ℤ) = (10 : ℤ) * q (4 * k + 9) + q (4 * k + 8) := by
    have h := step (4 * k + 8)
    rw [show 4 * k + 8 + 2 = 4 * k + 10 by ring, tcv] at h
    simpa [tailCoeff] using h
  have e6 : (q (4 * k + 11) : ℤ) = (3 : ℤ) * q (4 * k + 10) + q (4 * k + 9) := by
    have h := step (4 * k + 9)
    rw [show 4 * k + 9 + 2 = 4 * k + 11 by ring, tcv] at h
    simpa [tailCoeff] using h
  linear_combination (-1 : ℤ) * e0 + (3 : ℤ) * e1 + (-31 : ℤ) * e2 + (96 : ℤ) * e3 + (31 : ℤ) * e4 + (3 : ℤ) * e5 + (1 : ℤ) * e6


lemma rec8 (m : ℕ) : (q (m + 8) : ℤ) = 254 * q (m + 4) - q m := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  interval_cases r
  · simpa using rec8_0 k
  · exact rec8_1 k
  · exact rec8_2 k
  · exact rec8_3 k

theorem final :
    (∀ n : ℕ, 8 ≤ n → (q n : ℤ) = 254 * (q (n-4) : ℤ) - (q (n-8) : ℤ)) ∧
    (mk (fun n => (q n : ℤ)) *
      ((1 - 16*X^2 + X^4) * (1 + 16*X^2 + X^4)) =
      (1 + 3*X - X^2) * (1 + 32*X^2 + X^4)) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [show m + 8 - 4 = m + 4 by omega, show m + 8 - 8 = m by omega]
    exact rec8 m
  · have hden : ((1 - 16*X^2 + X^4) * (1 + 16*X^2 + X^4) : PowerSeries ℤ) = 1 - 254 * X^4 + X^8 := by ring
    have hnum : ((1 + 3*X - X^2) * (1 + 32*X^2 + X^4) : PowerSeries ℤ) =
        1 + C (3 : ℤ) * X + C (31 : ℤ) * X^2 + C (96 : ℤ) * X^3 - C (31 : ℤ) * X^4 + C (3 : ℤ) * X^5 - X^6 := by
      have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
      have h31 : (C (31 : ℤ) : PowerSeries ℤ) = 31 := map_ofNat C 31
      have h96 : (C (96 : ℤ) : PowerSeries ℤ) = 96 := map_ofNat C 96
      rw [h3, h31, h96]; ring
    rw [hden, hnum]
    ext n
    have hL : coeff n (mk (fun n => (q n : ℤ)) * (1 - 254 * X^4 + X^8)) =
        (q n : ℤ) - 254 * (if 4 ≤ n then (q (n - 4) : ℤ) else 0) + (if 8 ≤ n then (q (n - 8) : ℤ) else 0) := by
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mk,
        show mk (fun n => (q n : ℤ)) * (254 * X ^ 4) = C (254 : ℤ) * (X ^ 4 * mk (fun n => (q n : ℤ))) by
          simp [map_ofNat]; ring,
        coeff_C_mul, show mk (fun n => (q n : ℤ)) * X ^ 8 = X ^ 8 * mk (fun n => (q n : ℤ)) by ring,
        coeff_X_pow_mul', coeff_X_pow_mul']
      split_ifs <;> simp
    rw [hL]
    by_cases h8 : 8 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      rw [if_pos (by omega), if_pos h8, show m + 8 - 4 = m + 4 by omega, show m + 8 - 8 = m by omega, rec8 m]
      simp only [map_add, map_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
      repeat rw [if_neg (by omega)]
      ring
    · interval_cases n <;>
        simp only [map_add, map_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X] <;>
        norm_num [q, tailCoeff]

end OMA.Oeis_a294973Proof

open OMA.Oeis_a294973Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := final
