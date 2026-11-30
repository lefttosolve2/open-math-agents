import Mathlib

/-!
# Admissible exponents for the waveguide NLS

Yongming Luo, *Normalized ground states and threshold scattering for focusing
NLS on ℝᵈ × 𝕋 via semivirial-free geometry*, Lemma 4.4.
https://arxiv.org/abs/2205.04969

For the exponents a and r of Lemma 4.2, the transformed pair
(4r/(αd), 2r/(r − α)) is L²-admissible and satisfies the two
Hölder exponent identities in (4.5). A Hölder conjugate is written
through its reciprocal, 1 − 1/p.
-/

namespace OMA.S_arxiv_2205_04969

def admissible (d : ℕ) (q r : ℝ) : Prop :=
  2 ≤ q ∧ 2 ≤ r ∧ 2 / q + (d : ℝ) / r = (d : ℝ) / 2 ∧ (q, d) ≠ (2, 2)

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (α a r : ℝ),
    0 < α → 2 < a → 2 < r → α / r < min 1 (2 / (d : ℝ)) →
    2 / a + (d : ℝ) / r = 2 / α →
    let q := 4 * r / (α * (d : ℝ))
    let s := 2 * r / (r - α)
    admissible d q s ∧
      1 - 1 / q = α / a + 1 / q ∧
      1 - 1 / s = α / r + 1 / s := by
  sorry

end OMA.S_arxiv_2205_04969
