import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1
import Mathlib

/-!
# Step `Erdos151…R3.H4.R1.H2.R1`: halve the finite range

`H2` of that reduction is `∀ m, H m = 10 → 40 ≤ m`. Contrapositively this is the assertion that `H m ≠ 10` for
every `m < 40` — a **finite** statement over the range `[0, 39]`, since for `m ≥ 40` the conclusion is
immediate.

The split halves that range at `m = 20`, which is the standard way to make a finite check tractable (each half is
a smaller computation, and the two can be discharged independently):

* `H1` — `m < 20 → H m ≠ 10`;
* `H2` — `20 ≤ m < 40 → H m ≠ 10`.

Both branches are genuinely used: `main` argues by contradiction — given `H m = 10`, if `m < 40` then `m` falls
in one of the two halves and the corresponding hypothesis contradicts `H m = 10`, so `40 ≤ m` by `omega`. Neither
half alone covers the range, and for `m ≥ 40` neither is needed.
-/

-- Reduction Erdos151.erdos_151.R3.H4.R1.H2.R1 of step Erdos151.erdos_151.R3.H4.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos151_erdos_151_R3_H4_R1_H2_R1

/-- The lower half of the finite range. -/
def H1 : Prop := ∀ m, m < 20 → Erdos151.H m ≠ 10

/-- The upper half of the finite range. -/
def H2 : Prop := ∀ m, 20 ≤ m → m < 40 → Erdos151.H m ≠ 10

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H4_R1.H2 := by
  intro h1 h2 m hm
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge m 20 with h | h
  · exact h1 m h hm
  · exact h2 m h (by omega) hm

end OMA.R_Erdos151_erdos_151_R3_H4_R1_H2_R1
