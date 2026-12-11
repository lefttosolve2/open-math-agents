import OMAReductions.R_wp_newman_s_conjecture_R1_H1_R1
import Mathlib

/-!
# Step `wp-newman…R1.H1.R1.H2.R1`: split off the modulus `M = 4`

`H2` of that reduction extends the equidistribution claim from primes to **prime powers that are not themselves prime**:

    ∀ M, IsPrimePow M → ¬ M.Prime → ∀ r, r < M → ∃ n, (Fintype.card (Nat.Partition n)) % M = r

The split is by `M = 4` versus `M ≠ 4`:

* `H1` — `M = 4 = 2²`: the **smallest** prime power that is not prime, and the only one whose modulus is `4`. Here the
  four residues `0, 1, 2, 3` must each be attained by a partition number — a concrete four-witness requirement over an
  explicit small range of `n`, with no uniformity in `M`.
* `H2` — `M` a prime power `q^k` with `k ≥ 2` other than `4` (so `M ∈ {8, 9, 16, 25, …}`). The general case, where the
  modulus is composite with a single prime divisor and the equidistribution argument must handle arbitrary prime-power
  moduli.

Both branches are nonempty (`M = 4` and `M = 8` both satisfy `IsPrimePow M` and `¬ M.Prime`), so there is no empty
branch. Neither is an identity (round 638): even `M = 4` requires four distinct witnesses.

Note the hypothesis `¬ M.Prime` is what makes this the *prime-power* case rather than duplicating `H1` of the parent —
the two together cover the primes and the higher prime powers, so the family's two hypotheses partition the prime-power
moduli.

**Rules checked before writing:** parent declares `namespace OMA.R_wp_newman_s_conjecture_R1_H1_R1` (round 619); no
`open` line (round 621 — verified); both branches inhabited (round 506/620); `n` is bound inside the existential so
`main` has no witness to choose (round 509).

Second hypothesis of this family's `R1.H1.R1` node; the family also has an `H2.R1` sibling tree, which is why it was
chosen at round 643 after the 3-hypothesis filter was exhausted.
-/

-- Reduction wp-newman-s-conjecture.R1.H1.R1.H2.R1 of step wp-newman-s-conjecture.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_wp_newman_s_conjecture_R1_H1_R1_H2_R1

/-- The modulus `M = 4`, the smallest non-prime prime power. -/
def H1 : Prop :=
  ∀ M : ℕ, IsPrimePow M → ¬ M.Prime → M = 4 → ∀ r : ℕ, r < M →
    ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

/-- The general prime-power case `M ≠ 4`. -/
def H2 : Prop :=
  ∀ M : ℕ, IsPrimePow M → ¬ M.Prime → M ≠ 4 → ∀ r : ℕ, r < M →
    ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 M hpw hnp
  by_cases h : M = 4
  · exact h1 M hpw hnp h
  · exact h2 M hpw hnp h

end OMA.R_wp_newman_s_conjecture_R1_H1_R1_H2_R1
