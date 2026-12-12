import OMAStatements.S_mo_369969

/-!
# Reduction mo-369969.R1: twin pairs in the form `6k ± 1`, split by the parity of `n`

Any twin pair `p, p + 2` with `p > 3` has the form `6k - 1, 6k + 1`. Here the interval
`(T n, T (n + 1))` lies far above 3, so it is enough to find an index `k` with `6k ± 1` both prime
and inside the interval. `main` turns such a `k` back into the pair `p = 6k - 1`, `p + 2 = 6k + 1`.
The interval has length `n + 1`, and `T n` is even or odd according to `n mod 4`. The two steps
separate the parities of `n`:

* `H1`: `n` even;
* `H2`: `n` odd.
-/

namespace OMA.R_mo_369969_R1

open OMA.S_mo_369969

/-- Even `n`: a twin pair `6k ± 1` strictly between consecutive triangular numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, 188805 ≤ T n → Even n →
    ∃ k : ℕ, (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ T n < 6 * k - 1 ∧ 6 * k + 1 < T (n + 1)

/-- Odd `n`: a twin pair `6k ± 1` strictly between consecutive triangular numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 188805 ≤ T n → Odd n →
    ∃ k : ℕ, (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ T n < 6 * k - 1 ∧ 6 * k + 1 < T (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_369969.main := by
  intro h1 h2 n hn
  obtain ⟨k, hp, hq, hlo, hhi⟩ :
      ∃ k : ℕ, (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ T n < 6 * k - 1 ∧
        6 * k + 1 < T (n + 1) := by
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he
    · exact h2 n hn ho
  have hk : 6 * k - 1 + 2 = 6 * k + 1 := by omega
  refine ⟨6 * k - 1, hp, ?_, hlo, ?_⟩
  · rw [hk]
    exact hq
  · omega

end OMA.R_mo_369969_R1
