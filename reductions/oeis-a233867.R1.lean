import OMAStatements.S_oeis_a233867

-- Reduction oeis-a233867.R1 of A233867: a(n) = |{0 < m < 2*n: m is a square with 2*n - 1 - phi(m) prime}|, where phi(.) is Euler's totient function (A000010).
-- Credit: @perturbedmuffin
-- Idea: a(n) > 0 as soon as one square m = j * j < 2n gives a prime 2n - 1 - phi(j * j), and
-- phi(j * j) = j * phi(j). Both parts of the conjecture are therefore existence statements for
-- witnesses: j with 2n - 1 - j * phi(j) prime (part (i)) and k with 2n - 1 -+ phi(k) both prime
-- (part (ii)). H1 is the finite range 2 <= n <= 1000 of both parts (a computation: up to n = 3000,
-- j <= 34 always works for (i), and for (ii) a prime k = q works, with 2n - q and 2n + q - 2 prime).
-- H2 and H3 are the open tails n > 1000 of parts (i) and (ii): Goldbach-type statements about
-- primes in the sparse set 2n - 1 - j * phi(j), and about pairs of primes symmetric about 2n - 1
-- whose half-gap is a totient value.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a233867_R1
open OMA.S_oeis_a233867

private theorem totient_mul_self (j : ℕ) : Nat.totient (j * j) = j * Nat.totient j := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    simp
  · have h := Nat.totient_gcd_mul_totient_mul j j
    rw [Nat.gcd_self] at h
    have hφ : 0 < Nat.totient j := Nat.totient_pos.mpr hpos
    have h' : Nat.totient j * Nat.totient (j * j) = Nat.totient j * (j * Nat.totient j) := by
      rw [h]
      ring
    exact Nat.eq_of_mul_eq_mul_left hφ h'

private theorem a_pos_of_witness {n j : ℕ} (hj : 0 < j) (hjn : j * j < 2 * n)
    (hp : (2 * n - 1 - j * Nat.totient j).Prime) : 0 < a n := by
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨j * j, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.mul_pos hj hj, hjn⟩, ⟨j, rfl⟩, ?_⟩⟩
  rw [totient_mul_self]
  exact hp

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 1000 →
    (∃ j : ℕ, 0 < j ∧ j * j < 2 * n ∧ (2 * n - 1 - j * Nat.totient j).Prime) ∧
      (3 ≤ n → ∃ k : ℕ, 0 < k ∧ k < 2 * n ∧ (2 * n - 1 - Nat.totient k).Prime ∧
        (2 * n - 1 + Nat.totient k).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ j : ℕ, 0 < j ∧ j * j < 2 * n ∧ (2 * n - 1 - j * Nat.totient j).Prime

def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ k : ℕ, 0 < k ∧ k < 2 * n ∧ (2 * n - 1 - Nat.totient k).Prime ∧
    (2 * n - 1 + Nat.totient k).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a233867.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro n hn
    by_cases hN : n ≤ 1000
    · obtain ⟨j, hj, hjn, hp⟩ := (h1 n hn hN).1
      exact a_pos_of_witness hj hjn hp
    · obtain ⟨j, hj, hjn, hp⟩ := h2 n (by omega)
      exact a_pos_of_witness hj hjn hp
  · intro n hn
    by_cases hN : n ≤ 1000
    · exact (h1 n (by omega) hN).2 hn
    · exact h3 n (by omega)

end OMA.R_oeis_a233867_R1
