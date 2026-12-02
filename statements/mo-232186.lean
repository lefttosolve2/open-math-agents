import Mathlib

namespace OMA.S_mo_232186

open Complex Filter
open scoped Topology Interval

/--
https://mathoverflow.net/questions/232186

Evaluate the upward contour integral with a logarithm at the vertex-shifted pair of
rays of angles plus and minus pi over four. Use the principal logarithm and square
root. With w equal to minus t times the original variable, the upper w-ray is
traversed outwards and the lower one inwards after accounting for the minus in the
differential. Both start at t and we truncate them where the real part of w is minus R.
The logarithm of the square root becomes half of log w minus half of log t.
The limit specifies the improper integral; harmonic is the usual rational harmonic sum.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/
def direction (upper : Bool) : ℂ := -1 + (if upper then I else -I)

def ray (a : ℝ) (upper : Bool) (x : ℝ) : ℂ := a + x * direction upper

noncomputable def contour (a : ℝ) (f : ℂ → ℂ) (R : ℝ) : ℂ :=
  (∫ x in (0:ℝ)..R+a, direction true * f (ray a true x)) -
  (∫ x in (0:ℝ)..R+a, direction false * f (ray a false x))

theorem main : ∀ (m : ℕ) (t : ℝ), 0 < t →
    Tendsto (fun R => ((t:ℂ)^m / (2*t)) *
      contour t (fun w => exp w / w^m * (log w - Real.log t)) R) atTop
      (𝓝 (match m with
        | 0 => -(Real.pi * I) / t
        | j+1 => Real.pi * I * (t:ℂ)^j / (j.factorial : ℂ) *
            ((harmonic j : ℂ) - Real.eulerMascheroniConstant - Real.log t))) := by
  sorry

end OMA.S_mo_232186
