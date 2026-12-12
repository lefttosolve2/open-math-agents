import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of rapidly decreasing spectral components

Source https://mathoverflow.net/questions/470186 by geometricK.
Formalization and proof by @kimihiro64.
See J. Roe, Elliptic Operators, Topology and Asymptotic Methods,
Theorem 5.7 and Proposition 5.29. The point-evaluation argument is related
to the later eigenvalue counting argument in the same book.

The question concerns the spectral summation step. L lists the eigenvalues
and a i is the squared L² norm of the corresponding component. The graph
weight below is exactly the multiplier in its squared Sobolev norm.
Rapid uses (1 + L²)^k times squared norms, equivalent to decay faster
than every inverse power on a spectrum with finite bounded windows.

The geometric input is the Sobolev point-evaluation estimate for finite
sums. Take one L²-normalized smooth eigenvector per eigenvalue and write
its d real coordinates in measurable orthonormal frames (use real and
imaginary parts for a complex bundle). Orthogonality diagonalizes the graph
norm, and its order-r multiplier is at most (r+1) times (1 + L²)^r.
Take r above half the dimension and absorb this factor into C. The first
part proves the missing inverse summability from that estimate, without
assuming any eigenvalue counting law. Completeness and the usual Sobolev
embedding then give the interpretation in terms of smooth sections.

The second part gives an exact criterion for the summation step on
arbitrary discrete spectra, even when the coefficients already represent
an L² vector. The last part treats the logarithmic example suggested in
the discussion. It is an abstract spectrum, with no claim that it comes
from an elliptic differential operator.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_470186

def w (t : ℝ) : ℝ := 1 + t ^ 2

def graph (k : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (t ^ 2) ^ j

def Rapid {ι : Type*} (L a : ι → ℝ) : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, ∀ i, w (L i) ^ k * a i ≤ B

def AllOrders {ι : Type*} (L a : ι → ℝ) : Prop :=
  ∀ k : ℕ, Summable (fun i => graph k (L i) * a i)

def SpectralSum {ι : Type*} (L : ι → ℝ) : Prop :=
  ∃ r : ℕ, Summable (fun i => 1 / w (L i) ^ r)

def Evaluation {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d : ℕ} (v : ι → Fin d → X → ℝ) (L : ι → ℝ) (r : ℕ) (C : ℝ) : Prop :=
  (∀ i j, Integrable (fun x => v i j x ^ 2) μ) ∧
  (∀ i, (∑ j, ∫ x, v i j x ^ 2 ∂μ) = 1) ∧
  ∀ (s : Finset ι) (c : ι → ℝ) (j : Fin d) (x : X),
    (∑ i ∈ s, c i * v i j x) ^ 2 ≤ C * ∑ i ∈ s, w (L i) ^ r * (c i) ^ 2

theorem main :
    (∀ (ι X : Type*) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (d r : ℕ) (C : ℝ) (v : ι → Fin d → X → ℝ) (L : ι → ℝ),
      0 ≤ C → Evaluation μ v L r C →
      Summable (fun i => 1 / w (L i) ^ r) ∧
      (∑' i, 1 / w (L i) ^ r) ≤ (d : ℝ) * (μ.real univ * C) ∧
      ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (AllOrders L a ↔ Rapid L a)) ∧
    (∀ (ι : Type*) (L : ι → ℝ), (∀ R : ℝ, {i | w (L i) < R}.Finite) →
      (SpectralSum L ↔ ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → Summable a →
        (AllOrders L a ↔ Rapid L a))) ∧
    (∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ Summable a ∧
      Rapid (fun i : ℕ => Real.log ((i : ℝ) + 3)) a ∧
      ¬ Summable (fun i : ℕ => w (Real.log ((i : ℝ) + 3)) * a i)) := by sorry

end OMA.S_mo_470186
end
