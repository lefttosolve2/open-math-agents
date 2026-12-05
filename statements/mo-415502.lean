import Mathlib

/-!
# Fourier singularities and long-time asymptotics

Victor Ramos asks when the Fourier transform determines a pointwise tail
of the form C exp(-at) t^(-v) with a power-saving relative error.
The sign convention in forward is the source's exp(+i w t).

For arbitrary integrable representatives there is an obstruction. Erasing
the values of a one-sided exponential at the positive integers leaves its
transform unchanged. The erased function cannot have any nonzero pointwise
normalized limit. For a function continuous at all sufficiently large
times, Gaussian-damped inversion recovers those values using only the real
frequency axis. It works even if the transform is not absolutely integrable.
Applying the stated weighted big-O test to that inverse characterizes
exactly the requested remainder. Separate limits recover the exponential
rate from the logarithm of the magnitude divided by time, the power from
the remaining logarithm divided by log time, and the complex amplitude
from the normalized inverse.

There are also direct spectral criteria. A pole of order n+1 in the
displayed family gives t^n times an exponential on the positive half-line.
Shifting the pole horizontally contributes a phase. The finite sum
formula recovers the residues, powers, and phases together, and allows
cancellations and oscillations. The square-root family instead gives
exp(-at)/sqrt(t). Thus the presence of a pole or a branch point alone
does not specify a common time exponent.

For the nonrational Stieltjes class, the proof derives the spectrum from
the time profile by Fubini. If its density h(u) differs from b*u^(v-1)
by at most K*u^(v+d-1) for u>0, the inverse differs from
b*Gamma(v)*exp(-at)/t^v by at most K*Gamma(v+d)*exp(-at)/t^(v+d).
This is a sufficient condition from an explicit representation of the
transform. The universal inverse criterion and the representative
obstruction are independent of that representation.

Original question by Victor Ramos
https://mathoverflow.net/questions/415502/
NIST Digital Library of Mathematical Functions, sections 2.3 and 2.4
https://dlmf.nist.gov/2.4
-/

open Set Filter MeasureTheory Module Metric Asymptotics Complex Real
open scoped Topology FourierTransform RealInnerProductSpace Complex
noncomputable section
namespace OMA.S_mo_415502

section
def forward (f : ℝ → ℂ) (w : ℂ) := ∫ t : ℝ, f t * Complex.exp (Complex.I*w*t)

def oneSided (t : ℝ) : ℂ := (Ioi (0:ℝ)).indicator (fun u : ℝ => (Real.exp (-u):ℂ)) t

def cutIntegers (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((range (Nat.cast : ℕ → ℝ))ᶜ).indicator f t
end

section
def cutContribution (a : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(a*t)) * ∫ u : ℝ in Ioi 0, h u * Real.exp (-(t*u))
end

section
def poleProfile (a : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun s : ℝ => (s:ℂ)^n * Complex.exp (-(a:ℂ)*s)) t
end

section
def damped (F : ℝ → ℂ) (c t : ℝ) :=
  ∫ w : ℝ, cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪t,w⟫) * F (-2*π*w)

def inverse (F : ℝ → ℂ) (t : ℝ) :=
  limUnder atTop (fun c : ℝ => damped F c t)
end

section
def normalized (a v : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  (Real.exp (a*t+v*Real.log t):ℂ)*f t

def hasTail (a v : ℝ) (C : ℂ) (d : ℝ) (f : ℝ → ℂ) : Prop :=
  (fun t => normalized a v f t-C) =O[atTop] (fun t : ℝ => t^(-d))
end

section
def halfProfile (a : ℝ) (t : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun s : ℝ => Complex.exp (-(a:ℂ)*s)/(Real.sqrt s:ℂ)) t
end

section
def mixture (a : ℝ) (h : ℝ → ℝ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (fun t => (cutContribution a h t:ℂ))

def spectrum (a : ℝ) (h : ℝ → ℝ) (w : ℂ) :=
  ∫ u : ℝ in Ioi 0, (h u:ℂ)/((a:ℂ)+u-Complex.I*w)
end

section
def rationalSpectrum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (n : ι → ℕ) (c : ι → ℂ) (w : ℝ) :=
  ∑ i ∈ s, c i * ((n i).factorial : ℂ) / ((a i:ℂ)-I*(w-b i))^(n i+1)
end

section
theorem main :
    (Integrable oneSided ∧ Integrable (cutIntegers oneSided) ∧
      (∀ᶠ t : ℝ in atTop, oneSided t = (Real.exp (-t):ℂ)) ∧
      (∀ w : ℂ, forward (cutIntegers oneSided) w = forward oneSided w) ∧
      ∀ (s : ℝ → ℂ) (C : ℂ), C ≠ 0 → ¬ Tendsto (fun t => cutIntegers oneSided t * s t) atTop (𝓝 C)) ∧
    (∀ (f : ℝ → ℂ), Integrable f → ∀ t : ℝ, ContinuousAt f t →
      Tendsto (fun c => damped (fun w : ℝ => forward f w) c t) atTop (𝓝 (f t))) ∧
    (∀ (f : ℝ → ℂ), Integrable f → (∀ᶠ t in atTop, ContinuousAt f t) →
      ∀ (a v d : ℝ) (C : ℂ), 0<d → C≠0 →
      (let g := inverse (fun w : ℝ => forward f w)
       (hasTail a v C d g ↔ hasTail a v C d f) ∧
       (hasTail a v C d f → Tendsto (fun t => -Real.log ‖g t‖ / t) atTop (𝓝 a) ∧
        Tendsto (fun t => -(Real.log ‖g t‖+a*t)/Real.log t) atTop (𝓝 v) ∧
        Tendsto (normalized a v g) atTop (𝓝 C)))) ∧
    (∀ (a : ℝ) (n : ℕ) (w : ℂ), -a < w.im →
      forward (poleProfile a n) w = (n.factorial:ℂ)/((a:ℂ)-I*w)^(n+1)) ∧
    (∀ (a : ℝ) (w : ℂ), -a < w.im →
      forward (halfProfile a) w = ((Real.pi:ℂ)/((a:ℂ)-I*w))^(1/2:ℂ)) ∧
    (∀ (m : ℕ) (a b : Fin m → ℝ) (n : Fin m → ℕ) (c : Fin m → ℂ), (∀ i, 0<a i) →
      ∀ t > (0:ℝ), inverse (rationalSpectrum Finset.univ a b n c) t =
        ∑ i, c i * ((t:ℂ)^n i * cexp (-(a i:ℂ)*t) * cexp (-I*b i*t))) ∧
    (∀ (a : ℝ) (h : ℝ → ℝ), IntegrableOn h (Ioi 0) →
      (∀ w : ℂ, -a<w.im → forward (mixture a h) w = spectrum a h w) ∧
      (∀ (v d b K : ℝ), 0<a → 0<v → 0<d →
        (∀ u > (0:ℝ), |h u-b*u^(v-1)| ≤ K*u^(v+d-1)) →
        ∀ t > (0:ℝ), ‖inverse (fun w : ℝ => spectrum a h w) t -
          (Real.exp (-(a*t))*(b*((1/t)^v * Real.Gamma v)):ℝ)‖ ≤
          Real.exp (-(a*t))*(K*((1/t)^(v+d)*Real.Gamma (v+d))))) := by
  sorry
end

end OMA.S_mo_415502
