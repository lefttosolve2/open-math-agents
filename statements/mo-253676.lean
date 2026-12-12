import Mathlib

/-!
# Fourth moment from Fourier coefficients

The fourth power of the \(L^4\) norm on the source cube is given by Parseval
applied to \(f^2\), with coefficients computed by absolutely convergent
inner convolutions. We normalize Haar measure to probability. The variable
\(x_i/(2\pi)\) identifies the source interval with the real period-one circle.
The formula allows complex values and arbitrary mean, so it applies to the
source's real-valued, zero-mean functions with real coefficients.

The additional assertion shows why arbitrary full-rank rational lattice
data cannot replace the complete cube frequencies without a support
assumption. The first cosine mode has zero coefficients on \(2\mathbb Z\)
and positive fourth moment.

Source: https://mathoverflow.net/questions/253676/integrating-an-n-fold-cauchy-product-of-a-fourier-series
Related one-dimensional question: https://math.stackexchange.com/questions/1958253/cauchy-product-of-fourier-series-with-itself
-/

namespace OMA.S_mo_253676

open MeasureTheory UnitAddTorus Set

noncomputable abbrev torusHaar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))

def cube (d : Type*) : Set (d → ℝ) :=
  univ.pi (fun _ => Ico (0 : ℝ) (2 * Real.pi))

noncomputable def onCube {d : Type*} (f : UnitAddTorus d → ℂ) (x : d → ℝ) : ℂ :=
  f (fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle))

noncomputable def cosMode : C(UnitAddCircle, ℂ) :=
  ((1 / 2 : ℂ)) • (fourier 1 + fourier (-1))

theorem main :
    (∀ (n : ℕ) (f : UnitAddTorus (Fin n) → ℂ), MemLp f ⊤ (torusHaar (Fin n)) →
      (∀ k : Fin n → ℤ, Summable (fun j : Fin n → ℤ =>
        ‖mFourierCoeff f (k - j) * mFourierCoeff f j‖)) ∧
      HasSum (fun k : Fin n → ℤ => ‖∑' j : Fin n → ℤ,
        mFourierCoeff f (k - j) * mFourierCoeff f j‖ ^ 2)
        (((2 * Real.pi) ^ n)⁻¹ * (∫ x in cube (Fin n), ‖onCube f x‖ ^ 4))) ∧
    (MemLp (cosMode : UnitAddCircle → ℂ) ⊤ AddCircle.haarAddCircle ∧
      (∀ t, (cosMode t).im = 0) ∧
      (∀ k : ℤ, (fourierCoeff cosMode k).im = 0) ∧
      (∀ j : ℤ, fourierCoeff cosMode (2 * j) = 0) ∧
      0 < ∫ t : UnitAddCircle, ‖cosMode t‖ ^ 4 ∂AddCircle.haarAddCircle) := by
  sorry

end OMA.S_mo_253676
