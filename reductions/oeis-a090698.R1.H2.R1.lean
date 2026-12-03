import OMAReductions.R_oeis_a090698_R1

-- Reduction oeis-a090698.R1.H2.R1 of step oeis-a090698.R1.H2
-- Credit: @nunukim

/-!
# More residue classes for A090698 (Librandi's conjecture): `2^(p-1) - 3` is never prime

With `p = 2 n^2 + 1` we have `2^(p-1) - 3 = 4^(n^2) - 3`. The step `R1.H2` handles
`n = 0, 1, 4 (mod 5)`. The parent reduction removed `n = 2, 3 (mod 5)` with the prime `11`.
The same trick works for other primes `q`: if `4^r = 3 (mod q)` for the residues `r` of `n^2`
modulo the order `d` of `4` modulo `q`, then `q` divides `4^(n^2) - 3` for the corresponding
classes of `n` modulo `d`:

* `q = 23` (`d = 11`): `4^4 = 3 (mod 23)`, `n^2 = 4 (mod 11)`, so `n = 2, 9 (mod 11)`.
* `q = 131` (`d = 65`): `n = 6, 19, 46, 59 (mod 65)`.
* `q = 59` (`d = 29`): `n = 5, 24 (mod 29)`.
* `q = 83` (`d = 41`): `n = 6, 35 (mod 41)`.

`H1` collects these finitely many classes (a finite check of residues, no primality of `p`
needed). `H2` is what remains: the primes `p = 2 n^2 + 1` with `n` outside all these classes.
This is the primality-avoidance core: for example `n = 21, 30, 36, 45, 66` have no prime
factor of `4^(n^2) - 3` below 2000. Among the 382 primes `2 n^2 + 1` with `n < 4000`,
`n = 2, 3 (mod 5)` accounts for 151, `H1` for 93 more, and 138 remain for `H2`.
-/

namespace OMA.R_oeis_a090698_R1_H2_R1

/-- For `n` in the classes `2, 9 (mod 11)`, `6, 19, 46, 59 (mod 65)`, `5, 24 (mod 29)` or
`6, 35 (mod 41)` (and `n = 2, 3 (mod 5)` excluded), `2^(p-1) - 3` is composite: one of
`23, 131, 59, 83` divides it and it is larger than that prime. -/
def H1 : Prop :=
  ∀ p n : ℕ, p = 2 * n ^ 2 + 1 → n % 5 ≠ 2 → n % 5 ≠ 3 →
    (n % 11 = 2 ∨ n % 11 = 9 ∨ n % 65 = 6 ∨ n % 65 = 19 ∨ n % 65 = 46 ∨ n % 65 = 59 ∨
      n % 29 = 5 ∨ n % 29 = 24 ∨ n % 41 = 6 ∨ n % 41 = 35) →
    ¬ (2 ^ (p - 1) - 3).Prime

/-- The remaining classes: `n` outside all the residue classes of `H1` and `n = 2, 3 (mod 5)`. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → p = 2 * n ^ 2 + 1 → n % 5 ≠ 2 → n % 5 ≠ 3 →
    ¬ (n % 11 = 2 ∨ n % 11 = 9 ∨ n % 65 = 6 ∨ n % 65 = 19 ∨ n % 65 = 46 ∨ n % 65 = 59 ∨
      n % 29 = 5 ∨ n % 29 = 24 ∨ n % 41 = 6 ∨ n % 41 = 35) →
    ¬ (2 ^ (p - 1) - 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090698_R1.H2 := by
  intro h1 h2 p n hp hpn h5a h5b
  by_cases hc : (n % 11 = 2 ∨ n % 11 = 9 ∨ n % 65 = 6 ∨ n % 65 = 19 ∨ n % 65 = 46 ∨ n % 65 = 59 ∨
      n % 29 = 5 ∨ n % 29 = 24 ∨ n % 41 = 6 ∨ n % 41 = 35)
  · exact h1 p n hpn h5a h5b hc
  · exact h2 p n hp hpn h5a h5b hc

end OMA.R_oeis_a090698_R1_H2_R1
