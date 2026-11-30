import Mathlib

/-!
# Parametrization of the travelling-wave envelope

Hana Formánková Levá, Gabriela Holubová, and Petr Nečesal,
*Lower Bounds for Admissible Values of the Travelling Wave Speed in Asymmetrically
Supported Beam*, equations (37)–(38) in the proof of Lemma 17.
https://arxiv.org/abs/2412.07500

For a positive period, the line equation and its stationarity condition under
the fixed-period constraint are equivalent to the explicit parametrization
of the envelope. The second length is half the period minus the first length.
-/

namespace OMA.S_arxiv_2412_07500

noncomputable def line (α β x y : ℝ) : ℝ :=
  α * (2 * x ^ 3) + β * (2 * y ^ 3) - 10 * (x + y) + 15 * (1 / x + 1 / y)

noncomputable def envelopeCoord (x y : ℝ) : ℝ :=
  (10 * x ^ 2 * y - 20 * x + 5 * y) / (2 * x ^ 4 * y)

theorem main : ∀ (T α β x : ℝ) (hT : 0 < T) (hx : 0 < x) (hTx : x < T / 2),
    let y := T / 2 - x
    (line α β x y = 0 ∧
      deriv (fun z => line α β z (T / 2 - z)) x = 0) ↔
      α = envelopeCoord x y ∧ β = envelopeCoord y x := by
  sorry

end OMA.S_arxiv_2412_07500
