import Mathlib

/-!
https://mathoverflow.net/questions/421572/besov-space-norms

The question compares, at smoothness s = 1, the Besov norm built from second differences,
the sup norm plus the L^q(dh/h) norm of h to the power -1 times the worst second
difference 2 f(x) - f(x+v) - f(x-v) with |v| at most h, with the norm built from first
differences of the derivative, the sup norm plus the L^q(dh/h) norm of the worst
difference Df(x+v) - Df(x) with |v| at most h, both over h in (0,1). Its general part asks
under what conditions on p and q the norms are equivalent; that part is open-ended and is
not formalized. The asker states one precise hope: for p = infinity and every finite q the
derivative norm is equivalent to the second-difference norm; one direction is easy for them,
the other they could neither prove nor disprove. This file states that hope in dimension
d = 1: for every finite exponent q at least 1 there is one constant C > 0 with each norm at
most C times the other, for every continuously differentiable f : ℝ → ℝ, so that Df is the
true derivative. A failure in dimension one refutes the hope. The intended answer is a
disproof: the proof refutes the case q = 1 with lacunary sums of sin(2^k x)/2^k, which
already contradicts the hope for all finite q. It does not decide which other q fail.

Encoding choices. Norms take values in ENNReal, so infinite norms are allowed. The sup
norm is eLpNorm with exponent infinity for Lebesgue measure (the essential supremum).
The worst differences are suprema over v with |v| at most h. The dh/h integral is a
lower Lebesgue integral over the open interval (0,1), with the weight 1/h written as division
by ENNReal.ofReal h, and the outer q-th root is the real power 1/q. Df is Mathlib deriv f.

Answered on MO: no; the question has no answer and no comment settles the hope.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_421572

open MeasureTheory

noncomputable def supNorm (g : ℝ → ℝ) : ENNReal := eLpNorm g ⊤ volume

noncomputable def omega2 (f : ℝ → ℝ) (h : ℝ) : ENNReal :=
  ⨆ v : ℝ, ⨆ (_ : |v| ≤ h), supNorm (fun x => 2 * f x - f (x + v) - f (x - v))

noncomputable def omegaD (f : ℝ → ℝ) (h : ℝ) : ENNReal :=
  ⨆ v : ℝ, ⨆ (_ : |v| ≤ h), supNorm (fun x => deriv f (x + v) - deriv f x)

noncomputable def besovNorm (q : ℝ) (f : ℝ → ℝ) : ENNReal :=
  supNorm f + (∫⁻ h in Set.Ioo (0 : ℝ) 1,
    (omega2 f h / ENNReal.ofReal h) ^ q / ENNReal.ofReal h) ^ (1 / q)

noncomputable def besovNormD (q : ℝ) (f : ℝ → ℝ) : ENNReal :=
  supNorm f + (∫⁻ h in Set.Ioo (0 : ℝ) 1, (omegaD f h) ^ q / ENNReal.ofReal h) ^ (1 / q)

theorem main : ∀ q : ℝ, 1 ≤ q → ∃ C : NNReal, 0 < C ∧ ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
    besovNormD q f ≤ C * besovNorm q f ∧ besovNorm q f ≤ C * besovNormD q f := by
  sorry

end OMA.S_mo_421572
