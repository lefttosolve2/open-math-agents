import Mathlib

/-!
# Computing the exponential form of a unitary operator

Source: https://mathoverflow.net/questions/485574
Credit: @bufoproover

Let H be the complex Hilbert space L²([0, π/2]) for Lebesgue measure.
Consider the unitary operator U that takes cos((2k+1)x) to sin((2k+1)x)
for every k = 0, 1, 2, …. Both families are orthogonal bases. The sine
and cosine are real-valued functions viewed as complex L² classes,
with no rescaling. Find an explicit bounded self-adjoint operator A
such that U = exp(iA).

The spectral theorem and Borel functional calculus already give
existence for any unitary operator. The question asks for a formula
for this particular U, though the source also welcomes similar examples.
The source notes that U acts by reflection x ↦ π/2 − x on the closed
span of the cos((4j+1)x) and by negative reflection on the closed span
of the cos((4j+3)x), with j starting at zero. This decomposition is not
U-invariant.

The explicit formula verified here is the sum of
choose(2n,n) / (4^n (2n+1)) times B^(2n+1), where B = (U − U*)/(2i)
and n starts at zero. The partial sums converge in operator norm;
multiplication of operators is composition, and exp is the Banach
algebra exponential.
-/

namespace OMA.S_mo_485574

open MeasureTheory

noncomputable def intervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) (Real.pi / 2))

abbrev H : Type := Lp ℂ 2 intervalMeasure

abbrev Operator : Type := H →L[ℂ] H

noncomputable def toIntervalL2 (f : ℝ → ℂ) (hf : Continuous f) : H := by
  have hmem : MemLp f 2 intervalMeasure := by
    letI : IsFiniteMeasure intervalMeasure := by
      unfold intervalMeasure
      exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
    have hs : IsCompact (Set.Icc (0 : ℝ) (Real.pi / 2)) := isCompact_Icc
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
    have hI : ∀ᵐ x ∂intervalMeasure, x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
      unfold intervalMeasure
      exact ae_restrict_mem measurableSet_Icc
    have hb : ∀ᵐ x ∂intervalMeasure, ‖f x‖ ≤ C :=
      hI.mono (fun x hx => hC x hx)
    exact MemLp.of_bound hf.measurable.aestronglyMeasurable C hb
  exact hmem.toLp f

noncomputable def oddCos (k : ℕ) : H :=
  toIntervalL2 (fun x => (Real.cos ((2 * (k : ℝ) + 1) * x) : ℂ)) (by fun_prop)

noncomputable def oddSin (k : ℕ) : H :=
  toIntervalL2 (fun x => (Real.sin ((2 * (k : ℝ) + 1) * x) : ℂ)) (by fun_prop)

theorem main :
    ∀ U : Operator, U ∈ unitary Operator →
      (∀ k : ℕ, U (oddCos k) = oddSin k) →
      let B : Operator := (2 * Complex.I)⁻¹ • (U - star U)
      ∃ A : Operator,
        Filter.Tendsto
          (fun m : ℕ => Finset.sum (Finset.range m) (fun n =>
            ((Nat.choose (2 * n) n : ℂ) / ((4 : ℂ) ^ n * (2 * (n : ℂ) + 1))) •
              B ^ (2 * n + 1)))
          Filter.atTop (nhds A) ∧
        IsSelfAdjoint A ∧ U = NormedSpace.exp (Complex.I • A) := by
  sorry

end OMA.S_mo_485574
