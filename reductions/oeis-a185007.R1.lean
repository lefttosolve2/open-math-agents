import OMAStatements.S_oeis_a185007
import Mathlib

/-! # Reduction oeis-a185007.R1: the A185007 conjecture via a three-mod-4 share bound

`main` says `a n ≤ ramanujan (3n)` for `n ≥ 1`, where `a n` and `ramanujan n` are the least
thresholds such that for all `x` past them the count of primes in `(x/2, x]` (all primes, or
just those `≡ 3 mod 4`) is at least `n`.

The intended mathematical proof (NOELOO6, note on this problem; also Shevelev–Moses):
for every `x`, at least a third of the primes in `(x/2, x]` are `≡ 3 mod 4`, i.e.
`pi(x) - pi(x/2) ≤ 3 * (pi_43(x) - pi_43(x/2))`.  Then `x ≥ ramanujan (3n)` gives
`3n ≤ pi(x) - pi(x/2) ≤ 3 * count_43`, hence `count_43 ≥ n`, so `a n ≤ ramanujan (3n)`
by minimality of `a n` (`Nat.sInf_le`).

* `H1`: the share bound for every natural `x`.
* `H2`: the characteristic property of `ramanujan m` as a least threshold: for `x` past it,
  the count of all primes in `(x/2, x]` is `≥ m` (this is `Nat.sInf_mem`, which needs the
  threshold set to be nonempty, i.e. that `pi(x) - pi(x/2) → ∞`).

`main` combines `H1`, `H2` and `Nat.sInf_le`; it is fully proved here.

Honest note on the hypotheses.
* `H1` is the mathematical content.  NOELOO6's argument proves it for `x ≥ 2^18` from
  Bennett–Martin–O'Bryant–Rechnitzer Cor. 1.6 (explicit bounds on `pi(t; q, a)`, not in
  Mathlib) plus a finite check below `2^18`.
* `H2` needs `pi(x) - pi(x/2) → ∞` (existence of Ramanujan primes).  Mathlib has
  Dirichlet's theorem on primes in arithmetic progressions but no explicit error terms
  and no statement of this form.
Neither ingredient exists in Mathlib at this pin. -/

namespace OMA.R_oeis_a185007_R1

open OMA.S_oeis_a185007

/-- Every `x` has at least a third as many primes `≡ 3 mod 4` as primes in `(x/2, x]`. -/
def H1 : Prop :=
  ∀ x : ℕ, cnt (fun _ => True) x ≤ 3 * cnt (fun p => p % 4 = 3) x

/-- `ramanujan m` is a valid threshold: past it, `(x/2, x]` holds at least `m` primes. -/
def H2 : Prop :=
  ∀ (m x : ℕ), 1 ≤ m → ramanujan m ≤ x → m ≤ cnt (fun _ => True) x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185007.main := by
  intro h1 h2 n hn
  -- `ramanujan (3n)` is a valid threshold for `a n`, so `a n` is at most it.
  apply Nat.sInf_le
  intro x hx
  have h3 : 3 * n ≤ cnt (fun _ => True) x := h2 (3 * n) x (by omega) hx
  have hshare : cnt (fun _ => True) x ≤ 3 * cnt (fun p => p % 4 = 3) x := h1 x
  omega

end OMA.R_oeis_a185007_R1
