import Mathlib

namespace OMA.S_mo_293941
open MeasureTheory Filter Set
open scoped Topology Pointwise
noncomputable section

def expn (p : ℝ) := 2-2/p
def high (n : ℕ) (p : ℝ) := max 1 ((n:ℝ)^(1-expn p))
def low (n : ℕ) (p : ℝ) := min 1 ((n:ℝ)^(1-expn p))
def rate (n : ℕ) (p : ℝ) := 1-low n p/high n p
def volFactor (n : ℕ) (p : ℝ) :=
  (2 * Real.Gamma (1+1/p))^n / Real.Gamma (1+(n:ℝ)/p)
def scale (n : ℕ) (p : ℝ) := n * volFactor n p * Real.sqrt (high n p)

def ballP (n : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i, |x i| ^ p ≤ 1}

/-- The Euclidean outer parallel volume derivative used in the source question. -/
def HasArea (n : ℕ) (p area : ℝ) : Prop :=
  Tendsto (fun e : ℝ =>
    ((volume (ballP n p + Metric.closedBall 0 e)).toReal -
      (volume (ballP n p)).toReal)/e) (𝓝[>] 0) (𝓝 area)

/-- Truncated one-coordinate exponential generating polynomial for a Dirichlet moment. -/
def factor (p : ℝ) (j : ℕ) : Polynomial ℝ :=
  ∑ d ∈ Finset.range (j+1), Polynomial.monomial d
    (Real.Gamma (1/p+expn p*d) / (Real.Gamma (1/p) * (d.factorial : ℝ)))

def raw (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  j.factorial * Real.Gamma ((n:ℝ)/p) * ((factor p j)^n).coeff j /
    (Real.Gamma ((n:ℝ)/p + expn p*j) * (high n p)^j)

def moment (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * k.choose j * raw n p j

/-- Remaining coefficient mass after k terms of the square-root expansion. -/
def mass : ℕ → ℝ
  | 0 => 1
  | k+1 => mass k * (2*k+1)/(2*k+2)

/-- Degree-k square-root truncation before taking its expectation. -/
def top : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, z => top k z - mass k / (2*k+2) * z^(k+1)

/-- Derivative evaluated by the same coefficient recurrence. -/
def slope : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, z => slope k z - mass k / (2*k+2) * ((k+1) * z^k)

/-- Law of the normalized Dirichlet statistic Z, built from independent gamma variables. -/
noncomputable def law (n : ℕ) (p : ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => ProbabilityTheory.gammaMeasure (1/p) 1)).map
    (fun x : Fin n → ℝ => 1 - (∑ i, (x i / ∑ j, x j)^(expn p)) / high n p)

def approx (n : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => approx n p k - mass k/(2*k+2) * moment n p (k+1)

/-- A finite numerical enclosure for the unnormalized Euclidean surface area
in every dimension n ≥ 2. The geometric rate supplies an explicit error at each degree. -/
theorem main : ∀ (n : ℕ) (p : ℝ), 2 ≤ n → 1 ≤ p →
    0 ≤ rate n p ∧ rate n p < 1 ∧
    ∃ area : ℝ, HasArea n p area ∧ ∀ k : ℕ,
      scale n p * (approx n p k - (rate n p)^(k+1)) ≤ area ∧
        area ≤ scale n p * approx n p k := by
  sorry

end
end OMA.S_mo_293941
