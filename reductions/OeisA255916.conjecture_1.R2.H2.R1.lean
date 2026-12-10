import OMAReductions.R_OeisA255916_conjecture_1_R2
import Mathlib

/-!
# Step `OeisA255916.conjecture_1.R2.H2.R1`: split off the least admissible `n = 41`

`H2` of that reduction is a positivity claim on a tail:

    ∀ n : ℕ, 40 < n → 0 < OeisA255916.a n

The hypothesis `40 < n` is a legible lower bound with no upper bound, so its least element is `41`. The split is by `n = 41` versus `n ≠ 41`.

**Round 830's legibility rule**: legible lower bound → cut at the bound. Twenty-third instance of the strictness rule (`40 < n` gives `41`).

**The conclusion `0 < OeisA255916.a n` is opaque positivity** at the minimum bound, mentioning no parity and no usable bound, so the parameter split is the only option.

**The parent carries no `open` line** (verified by grep, round 621), so `OeisA255916.a` is written fully qualified.

**A stale-negative conflict, handled by testing rather than trusting.** The occupied-path set (built at round 885) reports this path as absent, but round 813 filed the
same path in the same family. Either the set is missing an entry or my recollection of the path is wrong — and per rounds 762/788/792/803 the correct response is to
**test rather than infer**. The desk's verdict at submit is authoritative; the local set is advisory.

Both branches are nonempty (`n = 41` and `n = 42`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA255916_conjecture_1_R2` with no open; namespace convention verified by the check (round 856).
No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `40 < n → 0 < OeisA255916.a n`.
-/

-- Reduction OeisA255916.conjecture_1.R2.H2.R1 of step OeisA255916.conjecture_1.R2.H2
-- Credit: @thread3d

namespace OMA.R_OeisA255916_conjecture_1_R2_H2_R1

/-- The least admissible `n = 41`. -/
def H1 : Prop :=
  ∀ n : ℕ, 40 < n → n = 41 → 0 < OeisA255916.a n

/-- The remaining tail `n ≠ 41`. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → n ≠ 41 → 0 < OeisA255916.a n

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R2.H2 := by
  intro h1 h2 n h40
  by_cases h : n = 41
  · exact h1 n h40 h
  · exact h2 n h40 h

end OMA.R_OeisA255916_conjecture_1_R2_H2_R1
