import Mathlib

/-!
# The higher-rank tail of one-row coloured torus-knot invariants

Source: https://arxiv.org/abs/2207.03685, Conjecture 6.6.

We use the Rosso–Jones expansion (4.6) with Schur characters. To extract
an Adams coefficient, multiply `hₙ(x₁ᵖ,…,xᵣᵖ)` by the Weyl alternant and
read the coefficient of `x^(λ+δ)` with `δᵢ=r-i-1`. This is the determinant
of the zero-one matrix whose `(i,j)` entry tests whether `λᵢ+δᵢ-δⱼ` is a
nonnegative multiple of `p`. If `λ` has more than `p` rows, the first
`p+1` shifted row lengths are at least `r-p`, so two of those rows have the
same residue and hence identical entries. Otherwise the last `r-p` rows
force their diagonal entries, from the bottom up. The remaining columns
have exactly one value in each residue, and `λ = (n+μ₁,…,n+μₚ,0,…)`.
Adding `n` to all residues permutes those columns by a fixed cycle power;
normalizing by the coefficient for `μ = 0` cancels that permutation's sign.

The Casimir minus the power from the quantum dimension, measured from
`λ = (n,…,n,0,…)`, is `E(μ)/(2p)` with `E` below. The power is strictly
positive for `μ ≠ 0`. The Weyl dimension numerator separates into pairs
within the first `p` rows, pairs within the last `r-p` rows, and factors
from the cross pairs. The first type appears at rank `p`, the second
contributes the Weyl denominator at rank `r-p`, and the third tends
coefficientwise to 1. We use `t = q^(1/(2p))` to keep exponents integral.

Therefore the normalized limit at rank `r` is the rank-`p` limit (6.5)
multiplied by `Dₚ Dᵣ₋ₚ / Dᵣ`. Substituting (6.5) gives exactly (6.9).
The statement proves coefficientwise convergence with an explicit bound
on the colour. The stable numerator is the numerator of (6.5), recovered
coefficient by coefficient from equal-rank colours.
-/

namespace OMA.S_arxiv_2207_03685

open scoped BigOperators
open PowerSeries

abbrev Series := PowerSeries ℤ
abbrev Weight (p : ℕ) := Fin p → ℤ

def pairs (p : ℕ) : Finset (Fin p × Fin p) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

noncomputable def weights (p n : ℕ) : Finset (Weight p) :=
  (Fintype.piFinset (fun _ : Fin p => Finset.Icc (-(n : ℤ)) (((p-1)*n : ℕ) : ℤ))).filter
    (fun m => (∑ i, m i) = 0 ∧ Antitone m)

/-- The Schur coefficient after normalization by the trailing coefficient. -/
noncomputable def adamsSign {p : ℕ} (m : Weight p) : ℤ :=
  ∑ w : Equiv.Perm (Fin p), if ∀ i : Fin p,
      (m i + ((p - 1 - i.val : ℕ) : ℤ)) % p = ((p - 1 - (w i).val : ℕ) : ℤ)
    then (Equiv.Perm.sign w : ℤ) else 0

def energy {p : ℕ} (p' : ℕ) (m : Weight p) : ℕ :=
  p' * (∑ i, (m i).natAbs ^ 2) +
  (p' - p) * (∑ ij ∈ pairs p, (m ij.1 - m ij.2).toNat)

noncomputable def rootFactor (p k : ℕ) : Series := 1 - X ^ (2 * p * k)

noncomputable def denominator (p r : ℕ) : Series :=
  ∏ ij ∈ pairs r, rootFactor p (ij.2.val - ij.1.val)

noncomputable def inside {p : ℕ} (m : Weight p) : Series :=
  ∏ ij ∈ pairs p, rootFactor p ((m ij.1 - m ij.2).toNat + ij.2.val - ij.1.val)

noncomputable def cross {p : ℕ} (r n : ℕ) (m : Weight p) : Series :=
  ∏ ij : Fin p × Fin (r-p), rootFactor p
    (((n : ℤ) + m ij.1).toNat + (p - ij.1.val) + ij.2.val)

noncomputable def baseTerm {p : ℕ} (p' : ℕ) (m : Weight p) : Series :=
  C (adamsSign m) * X ^ energy p' m * inside m

/-- The numerator of the trailing-monomial-normalized Rosso–Jones series
of rank `r`, over the denominator `denominator p r`. -/
noncomputable def numerator (p p' r n : ℕ) : Series :=
  denominator p (r-p) * ∑ m ∈ weights p n, baseTerm p' m * cross r n m

/-- Equality in the power-series quotient modulo `t^(d+1)`. -/
abbrev through (d : ℕ) := Series ⧸ Ideal.span ({(X : Series) ^ (d+1)} : Set Series)

noncomputable def truncate (d : ℕ) : Series →+* through d := Ideal.Quotient.mk _

/-- The equal-rank stable numerator. The finite coefficient extraction
agrees with `(q;q)∞^(p−1) χ₀,₀` by (6.5). -/
noncomputable def vacuumNumerator (p p' : ℕ) : Series :=
  PowerSeries.mk fun d => coeff d (numerator p p' p (2*d+1))

noncomputable def normalizedInvariant (p p' r n : ℕ) : Series :=
  invOfUnit (denominator p r) 1 * numerator p p' r n

/-- The series of (6.9), with variable `t = q^(1/(2p))`. -/
noncomputable def conjecturedLimit (p p' r : ℕ) : Series :=
  invOfUnit (denominator p r) 1 * denominator p (r-p) * vacuumNumerator p p'

theorem main : ∀ p p' r d n : ℕ, 2 ≤ p → p < p' → p < r → 2*d+1 ≤ n →
    truncate d (normalizedInvariant p p' r n) =
      truncate d (conjecturedLimit p p' r) := by sorry

end OMA.S_arxiv_2207_03685
