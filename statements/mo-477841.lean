import Mathlib

/-!
# All orders of the Kummer expansion for the Landau-Zener parameters

Source https://mathoverflow.net/questions/477841 by Gnaphalium
Credit @cole-dexter and GPT-6 via Codex

We address the first question, the asymptotic series for the displayed
special function, on the real time axis. Write ξ = 1/ε with ε positive.
We specify x(t) = ₁F₁(iξ/4, 1/2, iξ t²) by its defining initial value
problem on this curve. Indeed Kummer's equation (DLMF 13.2.1) gives
x'' = 2 i ξ t x' - ξ² x with x(0) = 1 and x'(0) = 0, uniquely determining
the function. The two first order equations below are exactly this
system with y = x'/(iξ). The source's further question with arbitrary h
is treated separately in writing.

After removing the phase exp(i ξ t²/2) by multiplying by wave, the two
phases are ±ξ gap(t). The WKB structure specifies a single sequence of
smooth coefficients by transport equations and initial data. The estimate
for truncation through n is uniform on each compact real interval.
-/


namespace OMA.S_mo_477841
open Complex
open scoped ContDiff
noncomputable section

/-- Time measured by the integrated positive frequency. -/
noncomputable def gap (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.sqrt (1 + u ^ 2)

noncomputable def clockInv (s : ℝ) : ℝ := Function.invFun gap s

def cp (t : ℝ) : ℂ := ↑(Real.cos (Real.arctan t / 2) + Real.sin (Real.arctan t / 2))
def cm (t : ℝ) : ℂ := ↑(Real.cos (Real.arctan t / 2) - Real.sin (Real.arctan t / 2))
def speed (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)
def turn (t : ℝ) : ℝ := 1 / (2 * (1 + t ^ 2))

def wave (ξ t : ℝ) : ℂ := exp (-I * ξ * (t:ℂ)^2 / 2)
def coupling (s : ℝ) : ℝ := turn (clockInv s) / speed (clockInv s)

/-- Positive and negative phase coefficients, in component order (a,b) and (c,d). -/
structure WKB (q : ℝ → ℝ) (U0 V0 : ℂ) where
  a : ℕ → ℝ → ℂ
  b : ℕ → ℝ → ℂ
  c : ℕ → ℝ → ℂ
  d : ℕ → ℝ → ℂ
  smooth_a (n : ℕ) : ContDiff ℝ ∞ (a n)
  smooth_b (n : ℕ) : ContDiff ℝ ∞ (b n)
  smooth_c (n : ℕ) : ContDiff ℝ ∞ (c n)
  smooth_d (n : ℕ) : ContDiff ℝ ∞ (d n)
  a_zero (s : ℝ) : a 0 s = U0
  b_zero (s : ℝ) : b 0 s = 0
  c_zero (s : ℝ) : c 0 s = 0
  d_zero (s : ℝ) : d 0 s = V0
  init_U (n : ℕ) : a (n+1) 0 + c (n+1) 0 = 0
  init_V (n : ℕ) : b (n+1) 0 + d (n+1) 0 = 0
  da (n : ℕ) (s : ℝ) : HasDerivAt (a n) ((q s : ℂ) * b n s) s
  db (n : ℕ) (s : ℝ) : HasDerivAt (b n)
    (-2 * Complex.I * b (n+1) s - (q s : ℂ) * a n s) s
  dc (n : ℕ) (s : ℝ) : HasDerivAt (c n)
    (2 * Complex.I * c (n+1) s + (q s : ℂ) * d n s) s
  dd (n : ℕ) (s : ℝ) : HasDerivAt (d n) (-((q s : ℂ) * c n s)) s

namespace WKB

noncomputable section

open Complex

variable {q : ℝ → ℝ} {U0 V0 : ℂ} (W : WKB q U0 V0)

def trialU (ξ : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), ((ξ : ℂ)⁻¹)^j *
    (exp (I * ξ * s) * W.a j s + exp (-I * ξ * s) * W.c j s)

def trialV (ξ : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), ((ξ : ℂ)⁻¹)^j *
    (exp (I * ξ * s) * W.b j s + exp (-I * ξ * s) * W.d j s)

end
end WKB

theorem main :
    ∃ W : WKB coupling (1/2) (-1/2), ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ,
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, 0 < ξ → ∀ x y : ℝ → ℂ,
    x 0 = 1 → y 0 = 0 →
    (∀ t, HasDerivAt x (I * ξ * y t) t) →
    (∀ t, HasDerivAt y (I * ξ * (x t + 2 * t * y t)) t) →
    ∀ t ∈ Set.Icc (-T) T,
      ‖wave ξ t * x t - (cm t * W.trialU ξ n (gap t) - cp t * W.trialV ξ n (gap t))‖ ≤
        M * (ξ⁻¹)^(n+1) := by
  sorry

end
end OMA.S_mo_477841
