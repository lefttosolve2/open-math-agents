import Mathlib

/-!
# A large inscribed square on a centrally symmetric radial curve

Source: https://math.stackexchange.com/questions/5102549
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the centrally symmetric radial case, the curve is given by a
continuous positive radius rho with period pi. If every radius is
at least r, four equally spaced angles give an inscribed square
with squared side at least 2r².
-/

namespace OMA.S_mse_5102549

abbrev Point := ℝ × ℝ

noncomputable def point (rho : ℝ → ℝ) (t : ℝ) : Point :=
  (rho t*Real.cos t,rho t*Real.sin t)

noncomputable def quarterTurn (p : Point) : Point := (-p.2,p.1)

noncomputable def sqDist (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

theorem main (rho : ℝ → ℝ) (hcont : Continuous rho)
    (hperiod : ∀ t, rho (t+Real.pi) = rho t) (r : ℝ) (hr : 0 < r)
    (hmin : ∀ t, r ≤ rho t) :
    ∃ t : ℝ, point rho (t+Real.pi/2) = quarterTurn (point rho t) ∧
      point rho (t+Real.pi) = quarterTurn (point rho (t+Real.pi/2)) ∧
      point rho (t+3*Real.pi/2) = quarterTurn (point rho (t+Real.pi)) ∧
      2*r^2 ≤ sqDist (point rho t) (point rho (t+Real.pi/2)) := by
  sorry

end OMA.S_mse_5102549