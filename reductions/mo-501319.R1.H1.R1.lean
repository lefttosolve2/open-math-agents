import OMAReductions.R_mo_501319_R1
import Mathlib

/-!
# Step `mo-501319.R1.H1`: split the characterisation by direction

`H1` of that reduction is the exact characterisation of the positive zeros of `oddColumnSum`:

    ∀ n > 0, (oddColumnSum n = 0 ↔ n % 4 = 2 ∧ ¬ represented n)

An iff conclusion splits by **direction**, and the two directions are different obligations with different
proofs:

* `H1` (⟹) — vanishing of the column sum *forces* the arithmetic condition: `n ≡ 2 (mod 4)` and
  non-representability as `xy + yz + zx`. This is the hard direction: it must show that a vanishing sum
  cannot happen in any other residue class, and that a represented `n` can never vanish.
* `H2` (⟸) — the arithmetic condition *suffices*: for unrepresented `n ≡ 2 (mod 4)` the sum vanishes. This
  is a computation given non-representability.

Neither direction implies the other: an implication and its converse are independent statements, so a proof of
one leaves the other entirely open. `main` is the `⟨forward, backward⟩` constructor for `↔`.
-/

-- Reduction mo-501319.R1.H1.R1 of step mo-501319.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_501319_R1_H1_R1

open OMA.S_mo_501319

/-- The forward direction: a vanishing column sum forces `n ≡ 2 (mod 4)` and non-representability. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → oddColumnSum n = 0 → n % 4 = 2 ∧ ¬ represented n

/-- The backward direction: `n ≡ 2 (mod 4)` and unrepresented forces a vanishing column sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 ∧ ¬ represented n → oddColumnSum n = 0

theorem main : H1 → H2 → OMA.R_mo_501319_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨fun hz => h1 n hn hz, fun hc => h2 n hn hc⟩

end OMA.R_mo_501319_R1_H1_R1
