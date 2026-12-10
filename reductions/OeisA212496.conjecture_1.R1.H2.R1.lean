import OMAReductions.R_OeisA212496_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA212496.conjecture_1.R1.H2.R1`: split off the least admissible `n = 81`

`H2` of that reduction is a positivity claim on a tail:

    ∀ n : ℕ, 80 < n → 0 < OeisA212496.a n

The hypothesis `80 < n` is a legible lower bound with no upper bound, so its least element is `81`. The split is by `n = 81` versus `n ≠ 81`.

**The second `OeisA*` family this session**, after `OeisA196697` at round 885 — both fresh import chains taken from the refreshed 175-target pool. The shapes are
identical (opaque positivity on a tail) but the sequences are different, so the theorems differ; the content check is on the namespace.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Seventeenth instance of the strictness rule (`80 < n` gives `81`).

**The conclusion `0 < OeisA212496.a n` is opaque positivity** at the minimum bound, mentioning no parity and no bound usable as an axis (rounds 825/833). The parameter
split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA212496.a` is written fully qualified as the parent does.

**Occupancy verified per path** against the refreshed 28,719-path set; absent. Note the set was refreshed at round 885 and already predates round 885's own file, so it is
one round stale — a residual limitation. It did not matter here because this target is in a family nothing of mine has touched.

Both branches are nonempty (`n = 81` and `n = 82`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA212496_conjecture_1_R1` with no open; namespace convention verified by the check (round 856).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `80 < n → 0 <
OeisA212496.a n`.
-/

-- Reduction OeisA212496.conjecture_1.R1.H2.R1 of step OeisA212496.conjecture_1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA212496_conjecture_1_R1_H2_R1

/-- The least admissible `n = 81`. -/
def H1 : Prop :=
  ∀ n : ℕ, 80 < n → n = 81 → 0 < OeisA212496.a n

/-- The remaining tail `n ≠ 81`. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → n ≠ 81 → 0 < OeisA212496.a n

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_1_R1.H2 := by
  intro h1 h2 n h80
  by_cases h : n = 81
  · exact h1 n h80 h
  · exact h2 n h80 h

end OMA.R_OeisA212496_conjecture_1_R1_H2_R1
