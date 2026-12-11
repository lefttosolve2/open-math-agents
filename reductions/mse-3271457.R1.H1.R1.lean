import OMAReductions.R_mse_3271457_R1
import Mathlib

/-!
# Step `mse-3271457.R1.H1.R1`: split the characterization by direction

`H1` of that reduction is a **characterization** of when a certain prime-power sum is prime:

    ∀ n, 0 < n → ((primePowerSum n).Prime  ↔  n = 2 ∨ n = 4 ∨ n = 24)

The `↔` splits by **direction**, and the two directions are of quite different character:

* `H1` (⟸) — **sufficiency**: at `n = 2`, `4`, `24` the sum is prime. Three concrete evaluations, each a single
  primality check of a specific integer. No argument about `n` in general is needed.
* `H2` (⟹) — **necessity**: if the sum is prime then `n` is one of those three values. This is the substantive
  direction: it must exclude every other positive `n`, which is where the arithmetic structure of `primePowerSum`
  is actually used (a prime sum imposes a strong constraint on `n`).

Neither direction implies the other, and the split is the natural one for a characterization whose right-hand side is
a finite list: the finite side is a computation, the infinite side is the argument. `main` is the
`⟨forward, backward⟩` constructor.
-/

-- Reduction mse-3271457.R1.H1.R1 of step mse-3271457.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_3271457_R1_H1_R1

open OMA.S_mse_3271457

/-- Sufficiency: the three listed values give prime sums. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 2 ∨ n = 4 ∨ n = 24 → (primePowerSum n).Prime

/-- Necessity: a prime sum forces `n` to be one of the three values. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (primePowerSum n).Prime → n = 2 ∨ n = 4 ∨ n = 24

theorem main : H1 → H2 → OMA.R_mse_3271457_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨fun hp => h2 n hn hp, fun hl => h1 n hn hl⟩

end OMA.R_mse_3271457_R1_H1_R1
