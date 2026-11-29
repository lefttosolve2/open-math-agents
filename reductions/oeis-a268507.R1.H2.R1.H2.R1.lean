import OMAReductions.R_oeis_a268507_R1_H2_R1
import Mathlib

-- Reduction oeis-a268507.R1.H2.R1.H2.R1 of step oeis-a268507.R1.H2.R1.H2 (A268507 for
-- n = 7 mod 8, 3 not dividing n, n > 12511).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- What main proves outright: every NON-squarefree n of the step. A witness scales: if
-- m = w^2 + x^2 + y^2 + z^2 with the ordering and the square condition, then
-- k^2 m = (k w)^2 + (k x)^2 + (k y)^2 + (k z)^2 with the same ordering, and
-- x^2 y^2 + y^2 z^2 + z^2 x^2 is multiplied by k^4, still a square. If p^2 divides n for a
-- prime p, then p is not 2 (n is odd) and not 3 (3 does not divide n), so p^2 = 1 mod 8 and
-- m = n / p^2 is again 7 mod 8 and prime to 3. Strong induction on n then reduces every n to
-- its squarefree core (about 9% of the open values, n <= 4,000,000, are not squarefree).
--
-- What is left:
--   H1: the step for squarefree n <= 12511 (finite check; needed because the core of a large
--       n can be small). Every n <= 12511 has an explicit witness (w, x, y, x + y).
--   H2: the step for squarefree n > 12511, 3 not dividing n: the remaining hard case.
--
-- Tested: the step holds for every n = 7 mod 8 up to 20,000,000 (exhaustive C search, no
-- failure), so H1 (its whole range) and H2 (up to 20,000,000) are tested. For every open n up
-- to 4,000,000 there is even a witness with w^2 >= 0.55 n. Source of the conjecture: OEIS
-- A268507, conjecture (i) (Z.-W. Sun).

namespace OMA268507SQ

theorem scale (n k : ℕ) (hk : 0 < k)
    (h : ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧ k ^ 2 * n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
  obtain ⟨w, x, y, z, hw, hxw, hxy, hyz, hn, r, hr⟩ := h
  refine ⟨k * w, k * x, k * y, k * z, Nat.mul_pos hk hw, Nat.mul_le_mul_left k hxw,
    Nat.mul_le_mul_left k hxy, Nat.mul_le_mul_left k hyz, by rw [hn]; ring, k ^ 2 * r, ?_⟩
  have : (k * x) ^ 2 * (k * y) ^ 2 + (k * y) ^ 2 * (k * z) ^ 2 + (k * z) ^ 2 * (k * x) ^ 2 =
      k ^ 4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by ring
  rw [this, hr]; ring

theorem odd_sq_mod8 (p : ℕ) (hp : p % 2 = 1) : p * p % 8 = 1 := by
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases h with h | h | h | h <;> rw [h]

end OMA268507SQ

namespace OMA.R_oeis_a268507_R1_H2_R1_H2_R1

/-- Finite check: the step for squarefree `n ≤ 12511`, `3 ∤ n`. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 7 → n % 3 ≠ 0 → n ≤ 12511 → Squarefree n →
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

/-- The remaining hard case: the step for squarefree `n > 12511`, `3 ∤ n`. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 → n % 3 ≠ 0 → 12511 < n → Squarefree n →
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a268507_R1_H2_R1.H2 := by
  intro h1 h2
  have key : ∀ n : ℕ, n % 8 = 7 → n % 3 ≠ 0 →
      ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h8 h3
      by_cases hsq : Squarefree n
      · by_cases hs : n ≤ 12511
        · exact h1 n h8 h3 hs hsq
        · exact h2 n h8 h3 (by omega) hsq
      · rw [Nat.squarefree_iff_prime_squarefree] at hsq
        push Not at hsq
        obtain ⟨p, hp, m, hm⟩ := hsq
        have hp2 : p ≠ 2 := by
          rintro rfl
          omega
        have hp3 : p ≠ 3 := by
          rintro rfl
          omega
        have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
        have hp5 : 5 ≤ p := by
          have := hp.two_le
          omega
        have hpp := OMA268507SQ.odd_sq_mod8 p hodd
        have hm8 : m % 8 = 7 := by
          have : n % 8 = (p * p % 8) * (m % 8) % 8 := by rw [hm, Nat.mul_mod]
          rw [hpp, one_mul, Nat.mod_mod] at this
          omega
        have hm3 : m % 3 ≠ 0 := by
          intro h
          exact h3 (Nat.mod_eq_zero_of_dvd (hm ▸ Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) _))
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hm
            omega
          · exact h
        have h25 : 25 ≤ p * p := Nat.mul_le_mul hp5 hp5
        have hlt : m < n := by rw [hm]; nlinarith
        have := OMA268507SQ.scale m p (by omega) (ih m hlt hm8 hm3)
        rw [show p ^ 2 * m = n by rw [hm]; ring] at this
        exact this
  intro n h8 h3 _
  exact key n h8 h3

end OMA.R_oeis_a268507_R1_H2_R1_H2_R1
