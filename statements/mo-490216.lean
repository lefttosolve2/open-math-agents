import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Interpolated lattice walks need not solve the Dirichlet problem

Source https://mathoverflow.net/questions/490216 by Plemath.
Counterexample and formalization by @siddsg7.

Take the open square (−1,2)² with K × K removed. K is closed in [0,1]
and misses all rationals. Thus K × K has empty interior and is precisely
the inner boundary. Horizontal and vertical lines at rational coordinates
also show that the domain is path connected. Set the continuous boundary
data to one on the inner boundary and zero on the outer square.

We certify regularity by a stronger geometric condition: positive upper
exterior area density. At each inner point the complement takes up at
least 1/64 of a sequence of shrinking squares, proved below. On the
outer square even the exterior cone condition holds. To recall why
this suffices in the probabilistic definition used in the question:
starting at such a point, at time r² the Gaussian density on the square
of radius r is at least exp(−1)/(2πr²). Thus the probability of being
in the complement is bounded below along times decreasing to zero.
The limsup event has positive probability and Blumenthal's zero-one
law gives immediate hits almost surely.

Use only the continuity and boundary agreement of the Dirichlet solution
given in the question. In fact no continuous extension of these data
admits the proposed pointwise approximation. The exit law may be any
probability on interpolated grid edges. Every nearest-neighbor walk with
the stated linear interpolation has this support: one coordinate is
constant along each edge, including the exit point. The law need not
be calculated. We exhibit a fixed interior start and an explicit sequence
of meshes decreasing to zero along which all expected values are zero.
-/

namespace OMA.S_mo_490216

open MeasureTheory Set Filter Topology

noncomputable section

def box (x r : ℝ) := Icc (x - r) (x + r)

def Thick (K : Set ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ x ∈ K, ∀ y ∈ K, ∀ n,
    ENNReal.ofReal ((r n) ^ 2 / 16) ≤
      volume ((K ∩ box x (r n)) ×ˢ (K ∩ box y (r n)))

def domain (K : Set ℝ) : Set (ℝ × ℝ) :=
  (Ioo (-1) 2 ×ˢ Ioo (-1) 2) \ (K ×ˢ K)

def datum (K : Set ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if z ∈ K ×ˢ K then 1 else 0

def grid (a ε : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ m : ℤ, z.1 = a + m * ε ∨ z.2 = a + m * ε

def Claim : Prop :=
  ∃ K : Set ℝ, IsClosed K ∧ K.Nonempty ∧ K ⊆ Icc 0 1 ∧
    (∀ q : ℚ, (q : ℝ) ∉ K) ∧ IsOpen (domain K) ∧ Thick K ∧
    ∀ u : ℝ × ℝ → ℝ, (∀ z ∈ K ×ˢ K, ContinuousAt u z ∧ u z = 1) →
    ∃ a : ℝ, (a, a) ∈ domain K ∧ u (a, a) > 1/2 ∧
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ ν : ℕ → Measure (ℝ × ℝ), (∀ n, IsProbabilityMeasure (ν n)) →
      (∀ n, ∀ᵐ z ∂(ν n), grid a (ε n) z) →
      (∀ n, (∫ z, datum K z ∂(ν n)) = 0) ∧
      ¬ Tendsto (fun n => ∫ z, datum K z ∂(ν n)) atTop (𝓝 (u (a, a)))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_490216
