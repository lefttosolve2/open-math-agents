import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2
import Mathlib

/-!
# Step `Arxiv.1601.03081…R1.H2.R2.H1.R1`: split the two component equalities

`H1` of that reduction is a uniqueness statement for crystals with given components: if `(a,b)` and `(c,e)` both
describe a crystal of order `n`, with `a ≤ b` and `c ≤ e`, and the product of the four shifted entries is a perfect
square,

    ∃ t, ((a+1)(b+1)) · ((c+1)(e+1)) = t²

then `a = c ∧ b = e`.

The conclusion is a **conjunction of two equalities**, so it splits into the two determinations:

* `H1` — `a = c`: the smaller component is pinned;
* `H2` — `b = e`: the larger component is pinned.

Both are extracted from the *same* configuration hypotheses — the crystal description, the ordering constraints and
the square condition — which is what makes this a legitimate decomposition rather than two unrelated claims: a proof
pins one entry from the square-product relation and then either derives the other by symmetry (`a ≤ b`, `c ≤ e`
order the pairs identically) or re-extracts it. Neither half alone gives the full conclusion, and `main` conjoins
them with the pair constructor.
-/

-- Reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H1.R1 of step
-- Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H1_R1

open Arxiv.«1601.03081»

/-- The determination of the smaller component. -/
def H1 : Prop :=
  ∀ n a b c e : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →
    a ≤ b → c ≤ e → (∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2) →
    a = c

/-- The determination of the larger component. -/
def H2 : Prop :=
  ∀ n a b c e : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →
    a ≤ b → c ≤ e → (∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2) →
    b = e

theorem main : H1 → H2 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2.H1 := by
  intro h1 h2 n a b c e hab hce hle1 hle2 hsq
  exact ⟨h1 n a b c e hab hce hle1 hle2 hsq, h2 n a b c e hab hce hle1 hle2 hsq⟩

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H1_R1
