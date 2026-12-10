import OMAStatements.S_oeis_a308376

-- Reduction oeis-a308376.R1 of A308376: Least positive integer k < prime(n) such that k + k' is a square, where k' is the unique integer with 0 < k < prime(n) and k*k' == 1 mod prime(n)
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Sun's two conjectures on `k + k^-1 mod p`, separated

The OEIS entry records two conjectures of Zhi-Wei Sun about the inverses `k, k'` of a unit modulo a
prime `p`, and the pinned statement (`OMA.S_oeis_a308376.main`) is their conjunction:

* `H1` (square case): for every prime `p` outside `{2, 5, 7, 11, 43, 79}` there are `k, m` in
  `[1, p-1]` with `k * m ≡ 1 [MOD p]` and `k + m` a perfect square. Equivalently `a(n) = 0` only at
  the six listed primes, which is the form the entry states.
* `H2` (triangular case): for every prime `p > 18` there are such `k, m` with `k + m` triangular.

They are independent: the two conclusions are different arithmetic shapes, the exceptional set of
`H1` is a genuine obstruction list (for `p = 5` every unit sums to something non-square with its
inverse), and `H2` has no exception above `18`. A proof or a refutation of one of them now closes its
own step, and a refutation is a single prime with no admissible pair, which is decidable.
-/

namespace OMA.R_oeis_a308376_R1

/-- Sun's first conjecture: `k + k^-1` is a square for every prime outside `{2, 5, 7, 11, 43, 79}`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ ({2, 5, 7, 11, 43, 79} : Finset ℕ) →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧ k * m ≡ 1 [MOD p] ∧
      IsSquare (k + m)

/-- Sun's second conjecture: `k + k^-1` is a triangular number for every prime `p > 18`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 18 < p →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧ k * m ≡ 1 [MOD p] ∧
      ∃ t : ℕ, k + m = t * (t + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308376.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a308376_R1
