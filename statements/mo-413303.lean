import Mathlib

/-!
# MathOverflow 413303: Birch's theorem for quartic forms in many variables

Source: https://mathoverflow.net/questions/413303
Credit: @YevhenDiachenko0

The asker quotes the minor-arc estimate (*) from Browning's exposition (Lemma 8.7 with the
factor min{1, |z| B^4}^(-n/24)):
  ∫_m |S| ≪ ∑_{q ≤ B^2} q^(1-n/24) ∫_{-1/(qB^2)}^{1/(qB^2)} min{1, |z| B^4}^(-n/24) dz,
and asks whether the concern makes sense that for n > 48 the integral on the right-hand side
explodes near z = 0 (because the min equals |z| B^4 there), so the stated minor-arc bound cannot
follow from (*). We prove the concern is correct: for every n > 48 and every B ≥ 1, each such
integral (Lebesgue integral of the nonnegative integrand, valued in [0, ∞]) is +∞ for every
q ≥ 1, and so is the whole right-hand side of (*) (q runs over 1, ..., ⌊B^2⌋).
The open-ended second part (how to repair the proof) is not formalized.
-/

namespace OMA.S_mo_413303

/-- the integrand `min{1, |z| B^4}^(-n/24)` of the right-hand side of `(*)` -/
noncomputable def integrand (n : ℕ) (B z : ℝ) : ENNReal :=
  ENNReal.ofReal ((min 1 (|z| * B ^ 4)) ^ (-(n : ℝ) / 24))

theorem main : ∀ n : ℕ, 48 < n → ∀ B : ℝ, 1 ≤ B →
    (∀ q : ℕ, 1 ≤ q →
      ∫⁻ z in Set.Icc (-(1 / (q * B ^ 2))) (1 / (q * B ^ 2)), integrand n B z = ⊤) ∧
    (∑ q ∈ Finset.Icc 1 ⌊B ^ 2⌋₊, ENNReal.ofReal ((q : ℝ) ^ (1 - (n : ℝ) / 24)) *
      ∫⁻ z in Set.Icc (-(1 / (q * B ^ 2))) (1 / (q * B ^ 2)), integrand n B z) = ⊤ := by
  sorry

end OMA.S_mo_413303
