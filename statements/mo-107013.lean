import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Birth–death rates from Legendre and Hermite recurrences

MathOverflow question https://mathoverflow.net/questions/107013/birth-death-process-associated-with-orthogonal-polynomials

Write the symmetric Jacobi recurrence as
(y p_n(y)=a_n p_{n+1}(y)+b_n p_n(y)+a_{n-1}p_{n-1}(y)), treating the last
coefficient as zero at n = 0. Choose a real spectral edge e where consecutive
p_n(e) have opposite signs, and set (Q_n(x)=p_n(e+x)/p_n(e)). This sign
condition holds at the lower endpoint of the support when the polynomials have
positive leading coefficients and every zero lies strictly above the endpoint.
Define
(λ_n=-a_n p_{n+1}(e)/p_n(e)) and
(μ_n=-a_{n-1}p_{n-1}(e)/p_n(e)), with (μ_0=0).
When the off-diagonal Jacobi coefficients are positive, both interior rates
are positive and the recurrence at the endpoint gives
(λ_n+μ_n=b_n-e). The shifted recurrence is the birth–death
eigenfunction equation with spectral variable x. The reversible weights are
(π_n=(p_n(e)/p_0(e))^2). For general inputs, whether the minimal process is
nonexplosive is an additional question about these rates. The classical
spectral representation is due to Karlin and McGregor
(https://doi.org/10.1090/S0002-9947-1957-0091566-1).

For Legendre, take (Q_n(x)=P_n(1-x)), where (P_n(1)=1), so the spectral
measure is uniform on [0,2]. The rates on n = 0,1,... are
(λ_n=(n+1)/(2n+1)), (μ_n=n/(2n+1)).
They sum to one and give (π_n=2n+1). These formulas agree with the classical
recurrence table (https://dlmf.nist.gov/18.9.i). The proof derives the
recurrence for Mathlib's shifted Legendre polynomials by coefficient
comparison, then substitutes x/2. Nonexplosion follows from the unit total
rate. For the embedded chain, the harmonic scale is
(H_n=Σ_{j=1}^n 1/j). On [0,m] the probability of reaching 0 before m
from i is (1-H_i/H_m), by the harmonic equation and its boundary values.
Since (H_m) diverges, the chain is recurrent. The weights have infinite sum,
so it is null recurrent. The spectral formula gives the return probability
at time t as half the integral of exp(-tx) over [0,2], and the checked
integral equals ((1-exp(-2t))/(2t)) for t > 0.

For monic Hermite, the multiplication recurrence has constant diagonal zero
and consecutive off-diagonal products proportional to n+1. This remains an
unbounded positive sequence after any nonzero affine stretching of the
spectral variable and any nonzero polynomial renormalizations. A birth–death
generator with constant diagonal has all individual rates bounded by that
diagonal, which bounds their products. Thus the full Hermite family does
not have a conservative birth–death representation by an affine change.
One can instead split the Hermite family into its even and odd parts and use
the squared spectral variable, which gives Laguerre with parameters -1/2 and
1/2 respectively (https://dlmf.nist.gov/18.7). The normalized Laguerre
recurrence has birth rate (n+α+1) and death rate n for (α>-1).
-/

namespace OMA.S_mo_107013

noncomputable section

open Polynomial Filter MeasureTheory
open scoped BigOperators Topology

def lowerCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else a (n - 1)

def endpointBirth (a : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ) (n : ℕ) : ℝ :=
  -a n * p (n + 1) edge / p n edge

def endpointDeath (a : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ) (n : ℕ) : ℝ :=
  -lowerCoeff a n * p (n - 1) edge / p n edge

def endpointWeight (p : ℕ → ℝ → ℝ) (edge : ℝ) (n : ℕ) : ℝ :=
  (p n edge / p 0 edge) ^ 2

def endpointNormalized (p : ℕ → ℝ → ℝ) (edge : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  p n (edge + x) / p n edge

def JacobiRecurrence (a diagonal : ℕ → ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℝ), x * p n x =
    a n * p (n + 1) x + diagonal n * p n x + lowerCoeff a n * p (n - 1) x

def BirthDeathRecurrence (birth death : ℕ → ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℝ), x * p n x =
    (birth n + death n) * p n x - birth n * p (n + 1) x - death n * p (n - 1) x

def shifted (n : ℕ) : ℝ[X] := (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

def coefficientMagnitude (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((n + k).choose k : ℝ)

def legendreBirth (n : ℕ) : ℝ := ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)

def legendreDeath (n : ℕ) : ℝ := (n : ℝ) / (2 * (n : ℝ) + 1)

def legendreWeight (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

def legendreSpectralPolynomial (n : ℕ) (x : ℝ) : ℝ := (shifted n).eval (x / 2)

def harmonicScale : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonicScale n + 1 / ((n : ℝ) + 1)

def legendreReturnIntegral (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..2, Real.exp (-t * x)

theorem main :
    (∀ (a diagonal : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ),
      JacobiRecurrence a diagonal p → (∀ n, 0 < a n) →
      (∀ n, p n edge * p (n + 1) edge < 0) →
      endpointDeath a p edge 0 = 0 ∧ (∀ n, 0 < endpointBirth a p edge n) ∧
      (∀ n, 0 < endpointDeath a p edge (n + 1)) ∧
      (∀ n, endpointBirth a p edge n + endpointDeath a p edge n = diagonal n - edge) ∧
      BirthDeathRecurrence (endpointBirth a p edge) (endpointDeath a p edge)
        (endpointNormalized p edge) ∧
      (∀ n, endpointWeight p edge n * endpointBirth a p edge n =
        endpointWeight p edge (n + 1) * endpointDeath a p edge (n + 1))) ∧
    (legendreDeath 0 = 0 ∧ ∀ n : ℕ, 0 < legendreBirth n ∧ 0 ≤ legendreDeath n ∧
      legendreBirth n + legendreDeath n = 1) ∧
    (∀ n : ℕ, legendreWeight n * legendreBirth n = (n : ℝ) + 1 ∧
      legendreWeight (n + 1) * legendreDeath (n + 1) = (n : ℝ) + 1) ∧
    (∀ n : ℕ, legendreSpectralPolynomial n 0 = 1) ∧
    BirthDeathRecurrence legendreBirth legendreDeath legendreSpectralPolynomial ∧
    (∀ n : ℕ,
      legendreBirth (n + 1) * (harmonicScale (n + 2) - harmonicScale (n + 1)) =
        legendreDeath (n + 1) * (harmonicScale (n + 1) - harmonicScale n)) ∧
    Tendsto harmonicScale atTop atTop ∧ (¬ Summable legendreWeight) ∧
    (legendreReturnIntegral 0 = 1 ∧ ∀ t : ℝ, 0 < t →
      legendreReturnIntegral t = (1 - Real.exp (-2 * t)) / (2 * t)) ∧
    (∀ (basisScale : ℕ → ℝ) (stretch diagonal c : ℝ),
      (∀ n, basisScale n ≠ 0) → stretch ≠ 0 → 0 < c →
      ¬ ∃ (birth death : ℕ → ℝ),
        (∀ n, 0 ≤ birth n ∧ 0 ≤ death n ∧ birth n + death n = diagonal) ∧
        (∀ n, -birth n = basisScale n / (stretch * basisScale (n + 1))) ∧
        (∀ n, -death (n + 1) =
          c * ((n : ℝ) + 1) * basisScale (n + 1) / (stretch * basisScale n))) := by
  sorry

end

end OMA.S_mo_107013
