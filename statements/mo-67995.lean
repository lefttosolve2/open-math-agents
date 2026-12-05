import Mathlib

/-!
# A two-dimensional Fourier integral with three Gamma factors

Source: https://mathoverflow.net/questions/67995

For a > 0 the inverse Fourier transform of the numerator is
(2π)² Γ(3a) exp(a(u+v)) / (1+exp u+exp v)^(3a).
Its expectation after an explicit Gaussian translation, integrated against
exp(-ct) for t > 0, gives a real, strictly positive formula for the full
integral at every positive gap c. As the first frequency tends to infinity,
the integral tends to zero with arbitrary dependence of the second frequency.

In the original problem the Gaussian translation has drift (-2t,-2t).
An exponential moment bound gives a finite positive limit as c decreases
to zero. Deleting the minus one from the first square removes the drift.
In that case the integral divided by log(1/c) tends to π Γ(a)³ / √3.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology
namespace OMA.S_mo_67995

def gap (a l : ℝ) := l - ((a-1)^2 + a^2+a^2)

def denominator (a l x y : ℝ) : ℂ :=
  (l:ℂ) - (((a:ℂ)-1+Complex.I*(x+y))^2 + ((a:ℂ)-Complex.I*x)^2 + ((a:ℂ)-Complex.I*y)^2)

def vertical (a t : ℝ) : ℂ := (a:ℂ) + I * t

def numerator (a x y : ℝ) : ℂ :=
  Gamma (vertical a (x+y)) * Gamma (vertical a (-x)) * Gamma (vertical a (-y))

abbrev Plane := ℝ × ℝ

def inverseIntegral (f : Plane → ℂ) (u v : ℝ) : ℂ :=
  ∫ z, Complex.exp (((u*z.1 + v*z.2 : ℝ) : ℂ) * I) * f z

def rate (u v : ℝ) := 1+Real.exp u+Real.exp v

def scaleD (a u v : ℝ) := (2*Real.pi)^2 * Real.exp (a*(u+v) - (3*a)*Real.log (rate u v))

def dirichlet (a u v : ℝ) := scaleD a u v * Real.Gamma (3*a)

def std : Measure ℝ := gaussianReal 0 1

def normals : Measure Plane := std.prod std

def shift (d t : ℝ) (g : Plane) : Plane :=
  (2*Real.sqrt t*g.1-d*t, Real.sqrt t*g.1+Real.sqrt (3*t)*g.2-d*t)

def value (a d u v t : ℝ) (g : Plane) :=
  dirichlet a (u+(shift d t g).1) (v+(shift d t g).2)

def profile (a d u v t : ℝ) := ∫ g, value a d u v t g ∂normals

def answer (a c d u v : ℝ) := ∫ t : ℝ in Ioi 0, Real.exp (-c*t) * profile a d u v t

def symmetricTail (a : ℝ) := Real.Gamma a ^ 3 * (Real.pi/Real.sqrt 3)

def critical (a : ℝ) := (a-1)^2 + a^2+a^2

def original (a l u v : ℝ) := inverseIntegral (fun z => numerator a z.1 z.2 / denominator a l z.1 z.2) u v

def symmetricDen (a l x y : ℝ) : ℂ :=
  (l:ℂ) - (((a:ℂ)+I*(x+y))^2 + ((a:ℂ)-I*x)^2 + ((a:ℂ)-I*y)^2)

def symmetric (a l u v : ℝ) := inverseIntegral (fun z => numerator a z.1 z.2 / symmetricDen a l z.1 z.2) u v

theorem main : ∀ a : ℝ, 0 < a →
    (∀ l, 0 < gap a l →
      Integrable (fun z : Plane => numerator a z.1 z.2 / denominator a l z.1 z.2) ∧
      (∀ u v, original a l u v = (answer a (gap a l) 2 u v : ℂ) ∧ 0 < answer a (gap a l) 2 u v) ∧
      (∀ (u v : ℝ → ℝ), Tendsto u atTop atTop → Tendsto (fun r => original a l (u r) (v r)) atTop (𝓝 0))) ∧
    (∀ u v, 0 < ∫ t : ℝ in Ioi 0, profile a 2 u v t) ∧
    (∀ u v, Tendsto (fun c => original a (critical a+c) u v) (𝓝[>] 0)
        (𝓝 ((∫ t : ℝ in Ioi 0, profile a 2 u v t : ℝ):ℂ))) ∧
    (∀ l, 0 < l-3*a^2 → ∀ u v, symmetric a l u v = (answer a (l-3*a^2) 0 u v : ℂ) ∧
        0 < answer a (l-3*a^2) 0 u v) ∧
    (∀ u v, Tendsto (fun c => (symmetric a (3*a^2+c) u v).re / Real.log c⁻¹)
        (𝓝[>] 0) (𝓝 (symmetricTail a))) := by
  sorry

end OMA.S_mo_67995
