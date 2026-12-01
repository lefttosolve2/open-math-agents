import Mathlib

/-!
# A242758: Shevelev's bound on twin-prime-related minimizers

Source: https://oeis.org/A242758
Credit: @Maticfu

Write `lpf m` for the least prime factor of `m` (Mathlib's `Nat.minFac`) and `p_n` for the `n`-th
prime. Shevelev's two auxiliary sequences are

* `A242719(n)`: the least even `k` with `lpf(k-3) > lpf(k-1) ≥ p_n` (data `10, 26, 50, 170, 170,
  362, …`),
* `A242720(n)`: the least even `k` with `lpf(k-1) > lpf(k-3) ≥ p_n` whose pair `{k-3, k-1}` is not
  a twin prime pair (data `12, 38, 80, 212, 224, 440, …`),

and it is easy to prove that `min (A242719 n) (A242720 n) ≥ p_n² + 1`. The entry's conjecture is
the matching upper bound `max (A242719 n) (A242720 n) ≤ p_n⁴` for every `n ≥ 2`; as recorded there,
together with the argument of the Shevelev link (arXiv:0912.4006) it implies that there are
infinitely many twin primes.

Because `A242719(n)` (resp. `A242720(n)`) is the *least* `k` of its kind, the bound
`A242719(n) ≤ p_n⁴` is equivalent to the existence of at least one such `k ≤ p_n⁴`, and likewise for
`A242720`; `main` states the conjecture in that existential form, which needs no minimization.

The rendering was checked against the data: these conditions reproduce the entry's terms
`A242719(2..6) = 10, 26, 50, 170, 170` and `A242720(2..6) = 12, 38, 80, 212, 224`, and the bound
`max (A242719 n) (A242720 n) ≤ p_n⁴` holds with room to spare (both are about `p_n²`).
-/

namespace OMA.S_oeis_a242758

/-- A242758: Shevelev's conjecture — for every `n ≥ 2` there is an even `k ≤ p_n⁴` with
`lpf(k-3) > lpf(k-1) ≥ p_n` (the class minimized by A242719), and an even `k ≤ p_n⁴` with
`lpf(k-1) > lpf(k-3) ≥ p_n` whose pair `{k-3, k-1}` is not a twin prime pair (the class minimized
by A242720). -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (∃ k : ℕ, Even k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
        Nat.minFac (k - 1) < Nat.minFac (k - 3) ∧ Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 1)) ∧
    (∃ k : ℕ, Even k ∧ k ≤ (Nat.nth Nat.Prime (n - 1)) ^ 4 ∧
        Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 3) ∧
        ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1))) := by
  sorry

end OMA.S_oeis_a242758
