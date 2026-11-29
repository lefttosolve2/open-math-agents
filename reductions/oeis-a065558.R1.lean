import OMAStatements.S_oeis_a065558
import Mathlib

namespace OMA.R_oeis_a065558_R1

open OMA.S_oeis_a065558

/-- a is multiplicative: GL_2(Z/mn) = GL_2(Z/m) x GL_2(Z/n) for coprime m, n. -/
def H1 : Prop := ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n

/-- For odd n, the maximal degree equals the Dedekind psi value. -/
def H2 : Prop := ∀ n : ℕ, Odd n → (a n : ℚ) = psi n

/-- For 2-powers 2^(k+1), the maximal degree is 2 * psi(2^k). -/
def H3 : Prop := ∀ k : ℕ, (a (2 ^ (k + 1)) : ℚ) = 2 * psi (2 ^ k)

/-- psi is multiplicative on coprime arguments. -/
def H4 : Prop := ∀ m n : ℕ, Nat.Coprime m n → psi (m * n) = psi m * psi n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a065558.main := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have h2m : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hc : Nat.Coprime (2 ^ (k + 1)) m := Nat.Coprime.pow_left _ h2m
  have hc' : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ h2m
  have e : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m := by ring
  rw [e, h1 _ _ hc, h4 _ _ hc', Nat.cast_mul, h3 k, h2 m hm]
  ring

end OMA.R_oeis_a065558_R1
