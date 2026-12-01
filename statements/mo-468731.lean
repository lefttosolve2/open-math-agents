import Mathlib

/-! # Running minimum of exponential random walks

Source: https://mathoverflow.net/questions/468731
Credit: @qingzhumengxiao

Xiao asks for the value of the logarithmic decay rate. Each coordinate is an
independent exponential waiting time of rate one. A zero-based index k ends
the first k.val + 1 waiting times. All logarithms are natural.
-/
namespace OMA.S_mo_468731

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

def barrierEvent (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : Fin n, (k.val + 1 : ℝ) + Real.sqrt (n : ℝ) * Real.sqrt (k.val + 1 : ℝ) ≤
    ∑ i ∈ Finset.Iic k, x i}

noncomputable def barrierProbability (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (barrierEvent n)

theorem main :
    Tendsto (fun n : ℕ ↦ Real.log (barrierProbability n) / (n : ℝ)) atTop
      (𝓝 (-(1/2 : ℝ) + Real.log (3/2) - Real.log 3/4)) := by
  sorry

end OMA.S_mo_468731
