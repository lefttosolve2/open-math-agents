import Mathlib

/-!
# Resolvent trace cancellation on the flat two-torus

Source: https://mathoverflow.net/questions/507110
Credit: @treybeathard-jpg

The question explicitly asks, as one possible answer, for a direct resolvent
explanation of the cancellation behind the vanishing first heat coefficient
of a pure connection Laplacian. We formalize that cancellation for its
leading two Born traces, including absolute summability in the Fourier
indices and absolute integrability of their combined tail. The coefficients
can be any square-summable complex Fourier profile. For a smooth connection
they are the two components of the connection's Fourier transform, and
Parseval identifies their mass with the zeroth Fourier coefficient of its
squared norm. We normalize the frequencies by 2π and use the corresponding
rescaled mass parameter μ.

The operator-level expansion and trace-class remainder estimates are given
in the accompanying proof's mathematical explanation.
-/

namespace OMA.S_mo_507110

noncomputable def weight (μ x y : ℝ) : ℝ := (μ + x ^ 2 + y ^ 2)⁻¹

abbrev Lattice := ℤ × ℤ

/-- Sum of the squared absolute values of the two Fourier components. -/
noncomputable def coefficientMass (a : Lattice → ℂ × ℂ) : ℝ :=
  ∑' q, (‖(a q).1‖ ^ 2 + ‖(a q).2‖ ^ 2)

/-- The potentially nonintegrable part of the first two traces. Changing its sign preserves
absolute integrability. Frequencies have been scaled by 2π. -/
noncomputable def leadingBornDifference (a : Lattice → ℂ × ℂ) (μ : ℝ) : ℝ :=
  coefficientMass a * (∑' k : Lattice, weight μ k.1 k.2 ^ 2) -
    4 * ∑' q : Lattice, ∑' k : Lattice,
      ‖(a q).1 * (k.1 : ℂ) + (a q).2 * (k.2 : ℂ)‖ ^ 2 * weight μ k.1 k.2 ^ 3

theorem main :
    (∀ μ u v : ℝ,
      (∑' k : Lattice, (u * (k.1 : ℝ) + v * (k.2 : ℝ)) * weight μ k.1 k.2 ^ 2) = 0) ∧
    ∀ a : Lattice → ℂ × ℂ, Summable (fun q => ‖(a q).1‖ ^ 2 + ‖(a q).2‖ ^ 2) →
      (∀ μ : ℝ, 1 ≤ μ →
        Summable (fun k : Lattice => weight μ k.1 k.2 ^ 2) ∧
        Summable (fun z : Lattice × Lattice =>
          ‖(a z.1).1 * (z.2.1 : ℂ) + (a z.1).2 * (z.2.2 : ℂ)‖ ^ 2 *
            weight μ z.2.1 z.2.2 ^ 3) ∧
        |leadingBornDifference a μ| ≤ 12800 * coefficientMass a / (μ * Real.sqrt μ)) ∧
      MeasureTheory.IntegrableOn (leadingBornDifference a) (Set.Ioi (1 : ℝ)) := by
  sorry

end OMA.S_mo_507110
