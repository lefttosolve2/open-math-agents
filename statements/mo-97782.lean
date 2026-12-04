import Mathlib

/-!
# Probability of a topologically non-trivial random walk on a finte torus

Source: https://mathoverflow.net/questions/97782
Credit: @bufoproover

Consider an unbiased nearest-neighbor random walk on the square lattice of a
two-dimensional torus of side length `L`, where `L` is any positive integer.
The walk starts at the origin and is trapped on its first return there, not
at time zero. What is the probability that the resulting loop is contractible?
More generally, what is the probability of each winding pair
`w = (w₁, w₂) ∈ ℤ × ℤ` at the first return, as a function of `L`?

The four directed steps east, west, north, and south are chosen independently
and uniformly, even when two directions lead to the same torus vertex.
They are indexed by `0, 1, 2, 3` in that order. The lifted position at time
`n` is the sum of the steps indexed from `0` through `n - 1`, with the empty
sum at time zero. The first return is the least positive time when both
lifted coordinates are divisible by `L`. Winding `w` means that the lifted
endpoint at that time is `(L * w₁, L * w₂)`. A path with no positive return
does not count toward any winding event. The contractible case is `w = (0, 0)`.

The statement gives the exact finite-`L` probability as a Fourier coefficient.
On `[-π, π]²`, let `G` be the average over `0 ≤ k, j < L` of
`1 / (1 - (cos((x + 2πk)/L) + cos((y + 2πj)/L))/2)`, away from `(0, 0)`.
The function to invert is `1 - 1/G`, with value `1` at `(0, 0)`. The coefficient
for `w` is obtained by integrating against `exp(-i * (w₁*x + w₂*y))` over
that square and dividing by `(2π)²`.
-/

namespace OMA.S_mo_97782

open MeasureTheory
open scoped BigOperators

abbrev Direction := ↥(Finset.range 4)

def step (d : Direction) : ℤ × ℤ :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

def liftedPosition (ω : ℕ → Direction) (n : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.range n, step (ω i)

noncomputable def walkMeasure : Measure (ℕ → Direction) := by
  letI : Nonempty Direction := ⟨⟨0, by decide⟩⟩
  exact Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Direction).toMeasure)

def windingEvent (L : ℕ) (w : ℤ × ℤ) : Set (ℕ → Direction) :=
  {ω | ∃ n : ℕ, 0 < n ∧
    liftedPosition ω n = ((L : ℤ) * w.1, (L : ℤ) * w.2) ∧
    ∀ m : ℕ, 0 < m → m < n →
      ¬ (((L : ℤ) ∣ (liftedPosition ω m).1) ∧
         ((L : ℤ) ∣ (liftedPosition ω m).2))}

noncomputable def green (L : ℕ) (x y : ℝ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ *
    (∑ k : Fin L, ∑ j : Fin L,
      (1 - (Real.cos ((x + 2 * Real.pi * (k.val : ℝ)) / (L : ℝ)) +
            Real.cos ((y + 2 * Real.pi * (j.val : ℝ)) / (L : ℝ))) / 2)⁻¹)

noncomputable def windingCharacteristic (L : ℕ) (x y : ℝ) : ℝ := by
  classical
  exact if x = 0 ∧ y = 0 then 1 else 1 - (green L x y)⁻¹

theorem main :
    ∀ L : ℕ, 0 < L → ∀ w : ℤ × ℤ,
      Complex.ofReal ((walkMeasure (windingEvent L w)).toReal) =
        Complex.ofReal (((2 * Real.pi) ^ 2)⁻¹) *
          (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            Complex.ofReal (windingCharacteristic L x y) *
              Complex.exp (-Complex.I * Complex.ofReal ((w.1 : ℝ) * x + (w.2 : ℝ) * y))) := by
  sorry

end OMA.S_mo_97782
