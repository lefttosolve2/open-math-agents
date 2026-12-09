import OMAReductions.R_mo_80690_R1
import Mathlib

/-!
# Step `mo-80690.R1.H2`: the parity split (Erdős–Straus)

`H2` of that reduction is the open tail of Erdős–Straus: for every `n > 10000` there are positive `x, y, z`
with `4/n = 1/x + 1/y + 1/z`.

The split is by **the parity of `n`**, and it is not cosmetic — it is the first step of every treatment of this
equation, because the two cases are of very different difficulty:

* `H2` (even `n`) is **not** an independent obligation in spirit: if `n = 2m` and `4/m = 1/x + 1/y + 1/z`,
  then `4/n = 1/(2x) + 1/(2y) + 1/(2z)`, so the even case follows from the odd case by a scaling identity.
  It is therefore expected to be routine once the odd case is known.
* `H1` (odd `n`) is where the actual difficulty sits, and every known partial result (the cases
  `n ≡ 2 (mod 3)`, `n ≢ 1 (mod 4)`, …, and the finite verifications) is an odd-`n` statement.

Both branches are inhabited above the threshold (there are odd and even `n > 10000`), so the split is sound
and loses nothing; `main` is `by_cases` on parity.

Note this reduction states the parity split but does **not** itself derive the even case from the odd one; that
implication is the standard scaling identity and is left to the even branch, where it makes that branch
tractable.
-/

-- Reduction mo-80690.R1.H2.R1 of step mo-80690.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_80690_R1_H2_R1

/-- The odd case, where the difficulty sits. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- The even case, which follows from the odd one by scaling `(x,y,z) ↦ (2x,2y,2z)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_mo_80690_R1.H2 := by
  intro h1 h2 n hn
  by_cases he : Even n
  · exact h2 n hn he
  · exact h1 n hn (Nat.not_even_iff_odd.mp he)

end OMA.R_mo_80690_R1_H2_R1
