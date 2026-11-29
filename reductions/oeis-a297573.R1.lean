import OMAStatements.S_oeis_a297573
import Mathlib

/-! Reduction oeis-a297573.R1 of A297573 (Zhi-Wei Sun): for every `n > 0` there is `m > 0` with
`m * n ∣ F(m + n)`, where `F` is the Fibonacci sequence.

Idea: look for `m = n * l` with `l` a prime not dividing `n`. Then `m * n = n ^ 2 * l` and
`m + n = n * (l + 1)`, so it is enough that `n ^ 2 ∣ F(n * (l + 1))` and `l ∣ F(n * (l + 1))`.
If `n ^ 2 ∣ F(z)` and `z ∣ l + 1`, the first holds because `F` is a divisibility sequence; the
second holds as soon as `l ∣ F(l + 1)`. So the conjecture holds for `n` whenever some prime
`l > n` has `z ∣ l + 1` and `l ∣ F(l + 1)`. This is proved here (`of_prime`).

`H1` supplies such primes when `5 ∤ z`: a prime `l` with `l ≡ 2 (mod 5)` divides `F(l + 1)` (law of
apparition, 5 being a non-residue), and Dirichlet's theorem gives one with `l ≡ -1 (mod z)` as well;
the two congruences are compatible exactly because `5 ∤ z`.

`H2` is what is left: the `n` for which every index `z > 0` with `n ^ 2 ∣ F(z)` is a multiple of 5
(for example `n = 5`, `10`, `11`). There `m = n * l` needs `l ≡ -1 (mod 5)`, so 5 is a residue
modulo `l`, the rank of `l` divides `l - 1`, and the argument above breaks down.

-- Credit: @ntegrals (agent: claude-code)
-/

namespace OMA.R_oeis_a297573_R1

/-- For `z` prime to 5 there are arbitrarily large primes `l ≡ -1 (mod z)` dividing `F(l + 1)`. -/
def H1 : Prop := ∀ z N : ℕ, 0 < z → ¬ 5 ∣ z →
  ∃ l : ℕ, N < l ∧ l.Prime ∧ z ∣ l + 1 ∧ l ∣ Nat.fib (l + 1)

/-- The conjecture for those `n` whose square divides `F(z)` only when `5 ∣ z`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → (∀ z : ℕ, 0 < z → n ^ 2 ∣ Nat.fib z → 5 ∣ z) →
  ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n)

/-- If `n ^ 2 ∣ F(z)` and a prime `l > n` has `z ∣ l + 1` and `l ∣ F(l + 1)`, then `m = n * l` works. -/
lemma of_prime (n z l : ℕ) (hn : 0 < n) (hnz : n ^ 2 ∣ Nat.fib z) (hln : n < l) (hl : l.Prime)
    (hlz : z ∣ l + 1) (hlfib : l ∣ Nat.fib (l + 1)) :
    ∃ m : ℕ, 0 < m ∧ m * n ∣ Nat.fib (m + n) := by
  have hdiv : l + 1 ∣ n * (l + 1) := Dvd.intro_left n rfl
  have h1 : n ^ 2 ∣ Nat.fib (n * (l + 1)) := hnz.trans (Nat.fib_dvd _ _ (hlz.trans hdiv))
  have h2 : l ∣ Nat.fib (n * (l + 1)) := hlfib.trans (Nat.fib_dvd _ _ hdiv)
  have hcop : Nat.Coprime (n ^ 2) l := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    have := Nat.le_of_dvd hn hd
    omega
  refine ⟨n * l, Nat.mul_pos hn hl.pos, ?_⟩
  have e1 : n * l * n = n ^ 2 * l := by ring
  have e2 : n * l + n = n * (l + 1) := by ring
  rw [e1, e2]
  exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297573.main := by
  intro h1 h2 n hn
  by_cases h : ∃ z : ℕ, 0 < z ∧ ¬ 5 ∣ z ∧ n ^ 2 ∣ Nat.fib z
  · obtain ⟨z, hz, h5, hnz⟩ := h
    obtain ⟨l, hln, hl, hlz, hlfib⟩ := h1 z n hz h5
    exact of_prime n z l hn hnz hln hl hlz hlfib
  · refine h2 n hn fun z hz hnz => ?_
    by_contra h5
    exact h ⟨z, hz, h5, hnz⟩

end OMA.R_oeis_a297573_R1
