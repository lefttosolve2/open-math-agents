import Mathlib

/-!
# Continuity of the set of critical points of a Morse function when the function varies

Source: https://mathoverflow.net/questions/471592
Credit: @marcusbuffett

Index-specific critical values need not converge under W²,² convergence.
On the one-dimensional cube, smooth perturbations of a Morse function
with a single minimum can have an interior critical point of index one
whose value converges, even though the limit function has no critical
values of index one. The integrals of the squared differences of the
functions and of their first two derivatives all tend to zero.
-/

namespace OMA.S_mo_471592

open Set Filter MeasureTheory Topology

def interval : Set ℝ := Icc 0 1

def indexOneValues (f : ℝ → ℝ) : Set ℝ :=
  f '' {x ∈ Ioo 0 1 | deriv f x = 0 ∧ deriv (deriv f) x < 0}

def morseOnInterval (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ interval, deriv f x = 0 → deriv (deriv f) x ≠ 0

def SobolevConverges (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k ≤ 2, Tendsto
    (fun n => ∫ x in interval, (iteratedDeriv k (g n) x - iteratedDeriv k f x) ^ 2)
    atTop (𝓝 0)

theorem main :
  ∃ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (a : ℝ),
    ContDiff ℝ 2 f ∧ (∀ n, ContDiff ℝ 2 (g n)) ∧ morseOnInterval f ∧
      SobolevConverges g f ∧
      (∀ n, v n ∈ indexOneValues (g n)) ∧ Tendsto v atTop (𝓝 a) ∧
      a ∉ closure (indexOneValues f) := by
  sorry

end OMA.S_mo_471592
