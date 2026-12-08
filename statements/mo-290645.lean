import Mathlib

/-!
# Largest eigenvalue of a symmetric random matrix with zero diagonal and uniform entries
Source: https://mathoverflow.net/questions/290645

The asker considers the n x n symmetric random matrix with zero diagonal whose strictly upper
triangular entries are independent uniform random variables on [0,1] (lower triangle by symmetry)
and asks for the asymptotic (n -> infinity) behaviour of its largest eigenvalue.

The claim below is the leading-order law: for every eps > 0 the probability that
|lambda_max / n - 1/2| > eps tends to 0, i.e. lambda_max = n/2 + o(n) in probability.
The random matrix is modelled by a family of probability spaces (one for each n) carrying
independent uniform variables indexed by the pairs i < j.
-/

namespace OMA.S_mo_290645

open MeasureTheory ProbabilityTheory Filter Topology

/-- The index set of the strictly upper triangular entries. -/
def Idx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The symmetric matrix with zero diagonal built from the upper triangular values `U`. -/
noncomputable def mat (n : ℕ) (U : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i < j then U i j else if j < i then U j i else 0

/-- The largest eigenvalue of a real symmetric matrix (junk value `0` if not symmetric). -/
noncomputable def lmax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : A.IsHermitian then ⨆ i, h.eigenvalues i else 0

theorem main : ∀ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
    (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
    (U : ∀ n, Fin n → Fin n → Ω n → ℝ)
    (_ : ∀ n, iIndepFun (fun p : Idx n => U n p.1.1 p.1.2) (P n))
    (_ : ∀ n (i j : Fin n), i < j → (P n).map (U n i j) = volume.restrict (Set.Icc (0 : ℝ) 1)),
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        (P n).real {ω | ε < |lmax (mat n (fun i j => U n i j ω)) / n - 1 / 2|})
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_290645
