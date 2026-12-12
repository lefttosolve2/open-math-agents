import Mathlib

/-!
# A bilateral sum of products of modified Bessel functions

For integer order the ordinary modified Bessel function (I_n(z)) is
the Fourier coefficient of (e^{z\cos\theta}) on the circle of period
(2\pi). The first assertion verifies the usual cosine-integral
normalization (NIST DLMF, (10.32.3), https://dlmf.nist.gov/10.32.E3).
The second asserts absolute convergence and evaluates the exact
bilateral (S_0(x,y)) asked for in the source.

Source: https://mathoverflow.net/questions/69641/recursive-sum-of-products-of-bessel-functions
The source credits Korsch, Klumpp and Witthaut, *On two-dimensional
Bessel functions*, https://arxiv.org/abs/quant-ph/0608216, equations (37)–(40).
-/

namespace OMA.S_mo_69641

noncomputable abbrev period : ℝ := 2 * Real.pi

instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

/-- The exponential of cosine, as a continuous function on the angle circle. -/
noncomputable def wave (z : ℂ) : C(AddCircle period, ℂ) where
  toFun θ := Complex.exp (z * ((fourier 1 θ).re : ℂ))
  continuous_toFun := by fun_prop

/-- Integer-order modified Bessel function of the first kind. -/
noncomputable def besselI (n : ℤ) (z : ℂ) : ℂ := fourierCoeff (wave z) n

noncomputable def summand (x y : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * besselI (2*n) x * besselI n y

theorem main :
    (∀ (n : ℤ) (z : ℂ), besselI n z =
      (1 / Real.pi) • ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (z * (Real.cos θ : ℂ)) * (Real.cos ((n : ℝ) * θ) : ℂ)) ∧
    (∀ x y : ℂ, Summable (fun n : ℤ => ‖summand x y n‖) ∧
      (∑' n : ℤ, summand x y n) =
        (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (x * (Real.cos θ : ℂ) - y * (Real.cos (2 * θ) : ℂ))) := by
  sorry

end OMA.S_mo_69641
