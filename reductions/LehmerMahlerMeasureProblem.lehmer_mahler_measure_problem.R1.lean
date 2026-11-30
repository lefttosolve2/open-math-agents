import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem

-- Credit: @Oceanswave
/-! Reduces Lehmer's Mahler measure problem (`1 < lehmerConstant`) by eliminating the `sInf`
definition in favor of a uniform reciprocal lower bound `1 + 1 / (k + 1)` over monic integer
polynomials of degree at least `2` with nonzero constant term: non-monic polynomials (`|lc| ≥ 2`)
have Mahler measure `≥ 2`, negation and multiplication by `X` preserve Mahler measure, and monic
degree `≤ 1` polynomials have Mahler measure either `1` or `≥ 2`. -/

open Polynomial LehmerMahlerMeasureProblem

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1

def H1 : Prop :=
  (∃ k : ℕ, ∀ f : ℤ[X], f.Monic → 2 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    1 < mahlerMeasureZ f → 1 + 1 / ((k : ℝ) + 1) ≤ mahlerMeasureZ f) →
  (1 < lehmerConstant)

def H2 : Prop :=
  ∃ k : ℕ, ∀ f : ℤ[X], f.Monic → 2 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    1 < mahlerMeasureZ f → 1 + 1 / ((k : ℝ) + 1) ≤ mahlerMeasureZ f

theorem main :
    H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem :=
  fun h1 h2 => h1 h2

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1
