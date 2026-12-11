import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1
import Mathlib

/-!
# Step `Erdos828…lehmer_conjecture.R1.H1.R1`: split off `n = 2`

`H1` of that reduction is Lehmer's conjecture in its totient form: no `n > 1` with `φ(n) ∣ n - 1` is composite.

    ∀ n : ℕ, 1 < n → Nat.totient n ∣ n - 1 → Prime n

The hypothesis `1 < n` makes `n = 2` the smallest admissible index, so the split is by `n = 2` versus `n ≠ 2`:

* `H1` — `n = 2`: here `φ(2) = 1`, and `1 ∣ 1` holds, so the hypothesis is **satisfied** and the conclusion `2.Prime` is
  immediate. This is a case where the divisibility condition actually holds and the number is prime — the positive instance
  that shows the implication is not vacuously true.
* `H2` — `n ≠ 2`, so `n ≥ 3`: the substantive range, where `φ(n) ∣ n - 1` is a severe constraint. Lehmer's conjecture says
  it has no composite solutions here, so this branch is where the arithmetic content lies.

`n = 2` is worth isolating because it is the one index at which the hypothesis is both satisfiable and trivially so
(`φ(2) = 1` divides everything) — it confirms the statement is not vacuous while requiring no number theory. Every `n ≥ 3`
has `φ(n) ≥ 2`, so the divisibility becomes a genuine restriction from there on.

Both branches are nonempty (`n = 2` satisfies the hypotheses with a true conclusion; `n = 3` satisfies `1 < n`), so no empty
branch, and `H1` is not an identity — it is the concrete computation `φ(2) = 1 ∧ 1 ∣ 1`.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1`; no
`open` line needed (`Nat.totient` and `Prime` are fully qualified); both branches nonempty (round 506/620); decidable axis,
no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** including `Nat.totient n ∣ n - 1` with the `ℕ`-subtraction (rounds 668–669) — the subtraction is truncated,
which matters for `n = 0, 1` but both are excluded by `1 < n`.

**Free-target check with content deduplication (round 681):** unique statement body, not merely a free path.

Selected with a **new filter**: free candidates carrying a *restrictive* hypothesis (`Prime`, `Odd`, `Squarefree`, …) rather
than merely many parameters — 79 such candidates exist, against ~7 remaining multi-parameter ones. The idea comes from round
684, where `¬ Prime n` made the split boundary genuinely nontrivial (4, not 2).
-/

-- Reduction Erdos828.erdos_828.variants.lehmer_conjecture.R1.H1.R1 of step
-- Erdos828.erdos_828.variants.lehmer_conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1

/-- The case `n = 2`, where `φ(2) = 1` and the conclusion is immediate. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Nat.totient n ∣ n - 1 → n = 2 → Prime n

/-- The range `n ≠ 2`, where the divisibility is a real constraint. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Nat.totient n ∣ n - 1 → n ≠ 2 → Prime n

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1.H1 := by
  intro h1 h2 n hn hdvd
  by_cases h : n = 2
  · exact h1 n hn hdvd h
  · exact h2 n hn hdvd h

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R1
