import Mathlib

/-!
# A Lavrentiev gap with both minima attained

Source: https://mathoverflow.net/questions/288335
Credit: @romechenko

Ferriero's polynomial example on `[-1,1]` has the zero path as a
Lipschitz minimizer and the cube-root profile as the absolutely
continuous minimizer, with endpoints fixed at zero. The added Borel
penalty in the free-endpoint version is zero on both paths. Any
continuous path with a nonzero endpoint pays infinite energy, so
both minimizers also work without prescribed endpoint values.
-/

namespace OMA.S_mo_288335

open MeasureTheory
open scoped ENNReal NNReal

def timeInterval : Set ℝ := Set.Icc (-1) 1

def Admissible (y v : ℝ → ℝ) : Prop :=
  IntegrableOn v timeInterval ∧
    ∀ t ∈ timeInterval, y t = y (-1) + ∫ s in (-1 : ℝ)..t, v s

def Regular (y : ℝ → ℝ) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K y timeInterval

noncomputable def profile (t : ℝ) : ℝ :=
  Real.rpow (1 - t ^ 2) (1 / 3)

noncomputable def profileDeriv (t : ℝ) : ℝ :=
  -(2 * t / 3) * Real.rpow (1 - t ^ 2) (-(2 / 3))

noncomputable def polynomial (K t x v : ℝ) : ℝ :=
  let w := 1 - t ^ 2
  let z := x ^ 3 - w
  (z ^ 4 / 4 + (15 / 8) * w * z ^ 3 / 3 + (7 / 8) * w ^ 2 * z ^ 2 / 2) *
    (K * v ^ 8 + 1)

noncomputable def freeIntegrand (K t x v : ℝ) : ℝ :=
  polynomial K t x v + if profile t < |x| then 1 / (1 - t ^ 2) else 0

noncomputable def action (L : ℝ → ℝ → ℝ → ℝ) (y v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in timeInterval, ENNReal.ofReal (L t (y t) (v t))

theorem main :
    ∃ K : ℝ, 0 < K ∧
      Admissible profile profileDeriv ∧
      action (polynomial K) profile profileDeriv = 0 ∧
      action (freeIntegrand K) profile profileDeriv = 0 ∧
      let E := action (polynomial K) (fun _ => 0) (fun _ => 0)
      0 < E ∧ E < ⊤ ∧ E = action (freeIntegrand K) (fun _ => 0) (fun _ => 0) ∧
      ∀ y v : ℝ → ℝ, Admissible y v → Regular y →
        E ≤ action (freeIntegrand K) y v ∧
        (y (-1) = 0 → y 1 = 0 → E ≤ action (polynomial K) y v) := by
  sorry

end OMA.S_mo_288335
