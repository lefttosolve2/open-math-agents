import OMAStatements.S_oeis_a263722

/-!
# Reduction oeis-a263722.R1

The statement is the contrapositive of: every even `k > 0` has a prime `p` with `k^2 + p^2` prime.
For even `k` the prime `p` must be odd, and `k^2 + p^2 ≡ 1 (mod 4)` (if `4 ∣ k`) or `≡ 5 (mod 8)` (if
`k ≡ 2 (mod 4)`), two different congruence regimes. So:

* `H1`: `k ≡ 0 (mod 4)`;
* `H2`: `k ≡ 2 (mod 4)`.
-/

namespace OMA.R_oeis_a263722_R1

/-- `k ≡ 0 (mod 4)`, `k > 0`: some prime `p` makes `k^2 + p^2` prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 4 = 0 → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime

/-- `k ≡ 2 (mod 4)`: some prime `p` makes `k^2 + p^2` prime. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 2 → ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263722.main := by
  intro h1 h2 k hk hno
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    obtain ⟨t, rfl⟩ := he
    rcases (by omega : (t + t) % 4 = 0 ∨ (t + t) % 4 = 2) with h | h
    · obtain ⟨p, hp, hq⟩ := h1 _ hk h
      exact hno p hp hq
    · obtain ⟨p, hp, hq⟩ := h2 _ h
      exact hno p hp hq
  · exact ho

end OMA.R_oeis_a263722_R1
