import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The finite-sample distribution of covariance with missing readings

Source: https://mathoverflow.net/questions/397019
Estimator: Karim Lounici, https://arxiv.org/abs/1201.2577
Credit: @mahmoodirfan

The question asks for a distribution and permits additional assumptions. The first identity
gives the full matrix probability for every Borel event, for an arbitrary iid row law and
independent Bernoulli indicators. Its independent scatter blocks specialize to Gaussian
Wishart blocks by taking the row law to be Gaussian. Centering at known means makes the
second moments covariances. The second identity gives the entire off-diagonal law for two
standardized Gaussian coordinates of correlation `r`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_397019
noncomputable section

abbrev Reading (d : ℕ) := Fin d → ℝ
abbrev Pattern (d : ℕ) := Fin d → Bool
abbrev Masks (n d : ℕ) := Fin n → Pattern d
abbrev Data (n d : ℕ) := Fin n → Reading d
abbrev CovMat (d : ℕ) := Fin d → Fin d → ℝ

def bitMass (p : unitInterval) (b : Bool) : ℝ≥0∞ :=
  if b then (unitInterval.toNNReal p : ℝ≥0∞)
  else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)

abbrev maskLaw (n d : ℕ) (p : unitInterval) : Measure (Masks n d) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => bernoulliMeasure true false p

abbrev rowLaw {d : ℕ} (n : ℕ) (P : Measure (Reading d)) : Measure (Data n d) :=
  Measure.pi fun _ : Fin n => P

def maskWeight {n d : ℕ} (p : unitInterval) (m : Masks n d) : ℝ≥0∞ :=
  ∏ t, ∏ j, bitMass p (m t j)

def observed {d : ℕ} (s : Pattern d) (x : Reading d) (i : Fin d) : ℝ :=
  if s i then x i else 0

def denominator {d : ℕ} (n : ℕ) (p : unitInterval) (i j : Fin d) : ℝ :=
  (n : ℝ) * (if i = j then (p : ℝ) else (p : ℝ) ^ 2)

def estimator {n d : ℕ} (p : unitInterval) (m : Masks n d) (x : Data n d) : CovMat d :=
  fun i j => (∑ t, observed (m t) (x t) i * observed (m t) (x t) j) / denominator n p i j

/-- Independent row draws for each reporting pattern. Only the rows selected for that
pattern enter its scatter matrix. This realizes the independent blocks on one product space. -/
abbrev BlockData (n d : ℕ) := Fin n → Pattern d → Reading d

abbrev blockLaw {d : ℕ} (n : ℕ) (P : Measure (Reading d)) : Measure (BlockData n d) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Pattern d => P

def grouped {n d : ℕ} (p : unitInterval) (m : Masks n d) (z : BlockData n d) : CovMat d :=
  fun i j => (∑ s : Pattern d, ∑ t : Fin n,
    if s = m t then observed s (z t s) i * observed s (z t s) j else 0) / denominator n p i j

/-- The usual independent-standard-normal construction of a standardized Gaussian pair. -/
def gaussianPair (r : ℝ) (z : ℝ × ℝ) : Reading 2 :=
  fun i => if i = 0 then (Real.sqrt (1+r)*z.1 + Real.sqrt (1-r)*z.2) / Real.sqrt 2
    else (Real.sqrt (1+r)*z.1 - Real.sqrt (1-r)*z.2) / Real.sqrt 2

abbrev normalRows (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)

def pairedWeight {n : ℕ} (p : unitInterval) (b : Fin n → Bool) : ℝ≥0∞ :=
  ∏ t, bitMass (p*p) (b t)

def squareSum {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ t, if b t then (x t) ^ 2 else 0

/-- Given the paired rounds, the two sums use independent standard normals. Each is a
chi-square with as many degrees of freedom as there are paired rounds. The empty sum is zero. -/
def squareDifference {n : ℕ} (p : unitInterval) (r : ℝ) (b : Fin n → Bool)
    (z : Fin n → ℝ × ℝ) : ℝ :=
  ((1+r) * squareSum b (fun t => (z t).1) -
   (1-r) * squareSum b (fun t => (z t).2)) / (2 * (n : ℝ) * (p : ℝ)^2)

theorem main :
    (∀ (n d : ℕ), 0 < n → ∀ (p : unitInterval), 0 < (p : ℝ) →
      ∀ (P : Measure (Reading d)) [IsProbabilityMeasure P] (A : Set (CovMat d)),
      MeasurableSet A →
      ((maskLaw n d p).prod (rowLaw n P))
          {u | estimator p u.1 u.2 ∈ A} =
        ∑ m : Masks n d, maskWeight p m * blockLaw n P {z | grouped p m z ∈ A}) ∧
    (∀ (n : ℕ), 0 < n → ∀ (p : unitInterval), 0 < (p : ℝ) →
      ∀ (r : ℝ), -1 ≤ r → r ≤ 1 → ∀ (A : Set ℝ), MeasurableSet A →
      ((maskLaw n 2 p).prod (normalRows n))
          {u | estimator p u.1 (fun t => gaussianPair r (u.2 t)) 0 1 ∈ A} =
        ∑ b : Fin n → Bool, pairedWeight p b * normalRows n {z | squareDifference p r b z ∈ A}) := by
  sorry

end
end OMA.S_mo_397019
