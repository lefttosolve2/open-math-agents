import Mathlib

/-!
# xy is not a function of h1(x) + h2(y) with continuous inner functions
Source: https://mathoverflow.net/questions/247975
Sprecher remarks that in a representation f(x_1,...,x_n) = Phi(sum h_i(x_i)) the outer
function Phi must be discontinuous, and cites Arnold's observation that f(x,y) = xy admits
no such representation with nice h_i. The asker doubts this because xy = exp(log x + log y).
Claim below: on the closed square [0,1]^2 there are NO continuous h1, h2 on [0,1] and NO
function Phi at all (continuous or not) with x*y = Phi(h1 x + h2 y). The exp/log trick fails
because log is not continuous (not even bounded) at 0 on [0,1]. In particular, with continuous
inner functions the outer function cannot even be discontinuous; any representation of xy in
this form must use discontinuous inner functions.
-/

namespace OMA.S_mo_247975

theorem main : ∀ (Φ h₁ h₂ : ℝ → ℝ), ContinuousOn h₁ (Set.Icc 0 1) → ContinuousOn h₂ (Set.Icc 0 1) →
    ¬ (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, x * y = Φ (h₁ x + h₂ y)) := by
  sorry

end OMA.S_mo_247975
