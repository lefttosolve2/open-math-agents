import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1

-- Credit: @Oceanswave

/-!
# Riemann Hypothesis: Functional-Equation and Conjugate-Symmetry Quarter-Strip Reduction

`riemannZeta.simple_prop_one_hundred.R1.H1` is `RiemannHypothesis`, asserting that every
nontrivial zero `s : ℂ` of `riemannZeta` (with `s ≠ 1` and `s ≠ -2 * (n + 1)`) lies on the
critical line `s.re = 1 / 2`.

This reduction establishes the full fourfold symmetry reduction of `RiemannHypothesis` to the
upper right open quarter-strip `{s : ℂ | 1 / 2 < s.re ∧ s.re < 1 ∧ 0 ≤ s.im}`:
1. **Critical-strip confinement & functional reflection**: using nonvanishing for `1 ≤ s.re`
   (`riemannZeta_ne_zero_of_one_le_re`), `riemannZeta 0 = -1 / 2 ≠ 0`, `Gammaℝ_eq_zero_iff`, and
   `completedRiemannZeta_one_sub`, every nontrivial zero `s` satisfies `0 < s.re < 1` and
   `riemannZeta (1 - s) = 0`.
2. **Schwarz reflection / conjugate symmetry**: analytic continuation on `{1}ᶜ` from the Dirichlet
   series region `1 < s.re` proves `riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s)`
   for all `s ≠ 1`.

* `H1`: Critical-strip confinement, functional reflection `s ↦ 1 - s`, and conjugate symmetry
  `s ↦ starRingEnd ℂ s` for `riemannZeta`.
* `H2`: Nonvanishing of `riemannZeta` on the upper right quarter-strip
  `1 / 2 < s.re ∧ s.re < 1 ∧ 0 ≤ s.im`.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R1

/-- Classical symmetry properties of `riemannZeta`: every nontrivial zero lies in `0 < s.re < 1`
and reflects to a zero at `1 - s`, and `riemannZeta` commutes with complex conjugation on `{1}ᶜ`. -/
def H1 : Prop :=
  (∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    0 < s.re ∧ s.re < 1 ∧ riemannZeta (1 - s) = 0) ∧
  (∀ s : ℂ, s ≠ 1 → riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s))

/-- Upper right quarter-strip Riemann Hypothesis: `riemannZeta s ≠ 0` for all `s : ℂ` with
`1 / 2 < s.re < 1` and `0 ≤ s.im`. -/
def H2 : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1.H1 := by
  intro h1 h2 s hs0 htriv hs1
  obtain ⟨hstrip, hconj⟩ := h1
  obtain ⟨hs_pos, hs_lt, h1s_zero⟩ := hstrip s hs0 htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hw_gt : (1 / 2 : ℝ) < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hw_lt : (1 - s).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    rcases le_or_gt 0 (1 - s).im with him | him
    · exact h2 (1 - s) hw_gt hw_lt him h1s_zero
    · have hw1 : 1 - s ≠ 1 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.sub_re, Complex.one_re] at hre
        linarith
      have hc_gt : (1 / 2 : ℝ) < (starRingEnd ℂ (1 - s)).re := by
        rw [Complex.conj_re]
        exact hw_gt
      have hc_lt : (starRingEnd ℂ (1 - s)).re < 1 := by
        rw [Complex.conj_re]
        exact hw_lt
      have hc_im : 0 ≤ (starRingEnd ℂ (1 - s)).im := by
        rw [Complex.conj_im]
        linarith
      have hc_zero : riemannZeta (starRingEnd ℂ (1 - s)) = 0 := by
        rw [hconj (1 - s) hw1, h1s_zero, map_zero]
      exact h2 (starRingEnd ℂ (1 - s)) hc_gt hc_lt hc_im hc_zero
  · rcases le_or_gt 0 s.im with him | him
    · exact h2 s hgt hs_lt him hs0
    · have hc_gt : (1 / 2 : ℝ) < (starRingEnd ℂ s).re := by
        rw [Complex.conj_re]
        exact hgt
      have hc_lt : (starRingEnd ℂ s).re < 1 := by
        rw [Complex.conj_re]
        exact hs_lt
      have hc_im : 0 ≤ (starRingEnd ℂ s).im := by
        rw [Complex.conj_im]
        linarith
      have hc_zero : riemannZeta (starRingEnd ℂ s) = 0 := by
        rw [hconj s hs1, hs0, map_zero]
      exact h2 (starRingEnd ℂ s) hc_gt hc_lt hc_im hc_zero

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R1
