import Mathlib

/-!
# On The Spectral Properties of Discrete Landscape Functions

Source: https://arxiv.org/abs/2608.11372
Authors: Aryaman Chandra and Sudhir Ranjan Jain
Credit: @marcusbuffett

Conjecture 6.2 (Second Chandra–Jain Conjecture) concerns the field degree
of the coefficient of an odd, non-coprime mode. The coefficient below uses
the cyclotomic formula of Proposition 4.1.
-/

namespace OMA.S_arxiv_2608_11372

open IntermediateField

noncomputable def modeRoot (N k : ℕ) : ℂ :=
  Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I / N)

noncomputable def coefficient (N k : ℕ) : ℂ :=
  let ω := modeRoot N k
  if Odd k then
    Complex.I * (Real.sqrt (2 / (N : ℝ)) : ℂ) * ω * (ω+1) / (1-ω)^3
  else 0

theorem main : ∀ N k : ℕ, 3 ≤ N → Odd k → 1 ≤ k → k < N → 1 < N.gcd k →
    let m := N / N.gcd k
    Module.finrank ℚ ℚ⟮coefficient N k⟯ = m.totient ∨
      Module.finrank ℚ ℚ⟮coefficient N k⟯ = 2 * m.totient := by
  sorry

end OMA.S_arxiv_2608_11372
