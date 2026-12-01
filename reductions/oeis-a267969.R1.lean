import OMAStatements.S_oeis_a267969
import Mathlib

open OMA.S_oeis_a267969

/-!
# A267969: the two halves of the conjectured list

Credit: @SebasBlackburn

The target splits into two independent halves over the finite window `1 <= k <= 526`.

`H1` is the positive half: every one of the 56 listed terms has a trajectory that reaches a
cycle avoiding `1`. This is finite: 56 starting values, each with an explicit cycle witness
`m, p`. The only mathematical ingredient beyond the enumeration is that an iterate cycle that
avoids `1` never returns to `1`, which follows from periodicity of `T` along the orbit.

`H2` is the negative half, and it is the open core: no unlisted `k <= 526` reaches a cycle
avoiding `1`. Of the 470 unlisted values, 58 provably reach `1` (a finite witness), while the
other 412 merge with the forward trajectories of 33 representative starts whose fate is unknown:
either divergence, or a further cycle of least period at least 196 (`5^q < 2^e` around a cycle
whose entries are all at least 527 already rules out period below 196). `H2` therefore encodes
exactly the open part of the 5x+1 problem and nothing else. An exhaustive iteration of the
unaccelerated map over `k <= 526` (300000 steps per start, exact integers) returns exactly 58
starts reaching `1`, exactly 56 entering a cycle -- and those 56 are exactly the entries of
`data` -- and 412 starts still unresolved, including 7. So neither refutation route of the
target is available in the data: no listed term reaches `1`, and no unlisted term is known to
cycle.

Why the target is not refutable by the observed data: an unlisted `k` such as 7, whose
trajectory has not been observed to reach `1`, is not a counterexample. Refuting the target
requires either `ReachesOtherCycle 7` (a genuine cycle, or eventual periodicity, which nobody
knows) or a listed term whose trajectory reaches `1` (none does). An unobserved trajectory is
evidence for nothing on either side of the iff.
-/

namespace OMA.R_oeis_a267969_R1

/-- Positive half: every listed term reaches a cycle that avoids 1. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 526 → k ∈ data → ReachesOtherCycle k

/-- Negative half: no unlisted `k <= 526` reaches a cycle that avoids 1. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 526 → k ∉ data → ¬ ReachesOtherCycle k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267969.main := by
  intro h1 h2 k hk1 hk2
  by_cases hk : k ∈ data
  · exact ⟨fun _ => hk, fun _ => h1 k hk1 hk2 hk⟩
  · exact ⟨fun hc => absurd hc (h2 k hk1 hk2 hk), fun hc => absurd hc hk⟩

end OMA.R_oeis_a267969_R1
