import Mathlib

/-!
# Fixed-size cubic residue matrices of Weiss and Zou

Source: https://arxiv.org/abs/2609.31330, Conjecture 4.1,
using Definitions 3.3, 3.6, 3.8 and the convention of Remark 3.4.
Credit: @MycroftZhu

We write r = m + t.  Quantifying over r and m in the natural numbers
is equivalent to the stated ranges for the integer t and the integer m.
On the good-reduction family the number of rows is r precisely when the
global Selmer ratio is 3^(r-m-2), by Corollary 2.11 and Theorem 3.10.
-/

namespace OMA.S_arxiv_2609_31330

/-- The absolute value suffices for prime divisibility and for the
rational-cube test on a nonzero integer, since the exponent is odd. -/
def deltaAbs (A : ℤ) (B : ℕ) : ℕ :=
  (A ^ 3 - 27 * (B : ℤ)).natAbs

/-- Increasing list of distinct prime factors. -/
def primesOf (n : ℕ) : List ℕ :=
  n.primeFactorsList.eraseDups

def shared (A : ℤ) (B : ℕ) : List ℕ :=
  (primesOf B).filter fun p => decide (p % 3 = 1 ∧ p ∣ deltaAbs A B)

def cols (A : ℤ) (B : ℕ) : List ℕ :=
  shared A B ++ (primesOf B).filter fun p =>
    decide (¬ (p % 3 = 1 ∧ p ∣ deltaAbs A B))

def rows (A : ℤ) (B : ℕ) : List ℕ :=
  shared A B ++ (primesOf (deltaAbs A B)).filter fun q =>
    decide (q % 3 = 1 ∧ ¬ q ∣ B)

/-- The pivot is the last prime in the column order whose valuation
in B is nonzero modulo 3. All pairs counted below have such a pivot. -/
def retainedCols (A : ℤ) (B : ℕ) : List ℕ :=
  let ps := cols A B
  let pivot := (ps.reverse.find? fun p => decide (B.factorization p % 3 ≠ 0)).getD 0
  ps.erase pivot

/-- For split row primes q and units a, this is the base-omega logarithm
of the cubic residue symbol.  The smaller of the two nontrivial cubic
roots of unity is the representative with exponent one. -/
def cubicLog (q a : ℕ) : ZMod 3 :=
  let h := a ^ ((q - 1) / 3) % q
  if h = 1 then 0 else if h < h ^ 2 % q then 1 else 2

def entry (A : ℤ) (B q p : ℕ) : ZMod 3 :=
  if q ∈ shared A B then
    if q = p then 2 * cubicLog q (B / q ^ (B.factorization q))
    else (B.factorization q : ZMod 3) * cubicLog q p
  else cubicLog q p

/-- Only evaluated for models having exactly r rows and m retained columns. -/
def reducedMatrix (A : ℤ) (B r m : ℕ) : Matrix (Fin r) (Fin m) (ZMod 3) :=
  fun i j => entry A B ((rows A B)[i.val]?.getD 0)
    ((retainedCols A B)[j.val]?.getD 0)

def admissible (r m X : ℕ) (z : ℤ × ℕ) : Prop :=
  let A := z.1
  let B := z.2
  let D := deltaAbs A B
  0 < B ∧ D ≠ 0 ∧
  (∀ p : ℕ, p.Prime → p ∣ A.natAbs → ¬ p ^ 3 ∣ B) ∧
  ¬ 3 ∣ A.natAbs ∧ ¬ 3 ∣ B ∧
  (¬ ∃ b : ℕ, b ^ 3 = B) ∧ (¬ ∃ d : ℕ, d ^ 3 = D) ∧
  max (A.natAbs ^ 3) B ≤ X ∧
  (cols A B).length = m + 1 ∧ (rows A B).length = r

noncomputable def stratum (r m X : ℕ) : Finset (ℤ × ℕ) := by
  classical
  exact ((Finset.Icc (-(X : ℤ)) (X : ℤ)).product (Finset.range (X+1))).filter
    (admissible r m X)

noncomputable def frequency {r m : ℕ} (M : Matrix (Fin r) (Fin m) (ZMod 3))
    (X : ℕ) : ℝ := by
  classical
  let S := stratum r m X
  exact (((S.filter fun z => reducedMatrix z.1 z.2 r m = M).card : ℝ) / (S.card : ℝ))

/-- Conjecture 4.1, ordered by the integral height max(|A|^3,B).
The integral-height limit agrees with the real-height limit. -/
theorem main : ∀ r m : ℕ, ∀ M : Matrix (Fin r) (Fin m) (ZMod 3),
    Filter.Tendsto (frequency M) Filter.atTop (nhds ((3 : ℝ) ^ (r * m))⁻¹) := by
  sorry

end OMA.S_arxiv_2609_31330
