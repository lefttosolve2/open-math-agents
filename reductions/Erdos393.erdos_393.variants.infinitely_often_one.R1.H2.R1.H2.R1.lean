import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1
import Mathlib

/-!
# Step `Erdos393…H2.R1.H2.R1`: split off the consecutive case `b - a = 1`

`H2` of that reduction: for coprime `a < b`, the gap `b - a` is coprime to the product `a * b`:

    ∀ a b : ℕ, a < b → a.Coprime b → (b - a).Coprime (a * b)

The gap `b - a` is at least `1` under `a < b`, and the value `1` is genuinely degenerate: `1` is coprime to every
integer, so that case needs no use of coprimality at all.

* `H1` — `b - a = 1`: the conclusion holds outright, since `gcd 1 m = 1`;
* `H2` — `b - a ≠ 1`, hence `b - a ≥ 2`: the substantive case, where the coprimality of `a` and `b` must be
  *used* — every prime dividing `b - a` is shown to divide neither `a` nor `b`, and the argument goes through
  `p ∣ b - a → p ∣ b ↔ p ∣ a`.

Both cases are inhabited (`a = 1, b = 2` and `a = 1, b = 3`) and exhaustive. `main` supplies the case by
`by_cases`. Note `H1` being easy is not a defect here: the boundary value is exactly the case the general
argument does not cover, which is why isolating it clarifies the real content of `H2`.
-/

-- Reduction Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R1.H2.R1 of step
-- Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1_H2_R1

/-- The consecutive case `b - a = 1`. -/
def H1 : Prop :=
  ∀ a b : ℕ, a < b → a.Coprime b → b - a = 1 → (b - a).Coprime (a * b)

/-- The case `b - a ≥ 2`, where coprimality of `a` and `b` must be used. -/
def H2 : Prop :=
  ∀ a b : ℕ, a < b → a.Coprime b → b - a ≠ 1 → (b - a).Coprime (a * b)

theorem main : H1 → H2 →
    OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H2 := by
  intro h1 h2 a b hab hcop
  by_cases h : b - a = 1
  · exact h1 a b hab hcop h
  · exact h2 a b hab hcop h

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1_H2_R1
