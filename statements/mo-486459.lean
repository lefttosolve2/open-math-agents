import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_486459

/-
Student, https://mathoverflow.net/questions/486459, and the self-answer
https://mathoverflow.net/a/486486. The summation step applies to Proposition
2.3 of Kwak and Kwon, https://ems.press/journals/aihpc/articles/14298070.
For dyadic indices L = 2^(m+u-k), M = 2^m, N = 2^(m+δ j), the
shifted single-block estimate in the answer contributes (L/M)^ε, with
ρ = 2^(-ε) and the fixed factor 2^(u ε) absorbed in K. The finitely
many offsets δ j encode the comparability of M and N. The inputs use
the single-block estimates after Hölder and Bernstein. The output
handles the entire sum, including all endpoint sequence exponents.
-/

/-- The weighted dyadic blocks whose sequence norm is the Besov seminorm. -/
noncomputable def blocks (F : ℤ → ℝ → ℝ) (p : ℝ≥0∞) (s : ℝ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ ((k : ℝ) * s) * (eLpNorm (F k) p volume).toReal

noncomputable def interaction (F G H : ℤ → ℝ → ℝ) {d : ℕ}
    (δ : Fin d → ℤ) (u : ℤ) (i : ℕ × Fin d × ℤ) : ℝ :=
  ∫ x, F (i.2.2 + u - i.1) x * G i.2.2 x * H (i.2.2 + δ i.2.1) x

theorem main :
    ∀ {d : ℕ} (δ : Fin d → ℤ) (u : ℤ)
      (F G H : ℤ → ℝ → ℝ) (p₁ p₂ p₃ q₁ q₂ q₃ : ℝ≥0∞)
      (s₁ s₂ s₃ : ℝ) (K ρ : ℝ≥0∞),
      K < ∞ → ρ < 1 → q₁⁻¹ + q₂⁻¹ + q₃⁻¹ = 1 →
      (∀ m, MemLp (F m) p₁ volume ∧ MemLp (G m) p₂ volume ∧ MemLp (H m) p₃ volume) →
      let a := blocks F p₁ s₁
      let b := blocks G p₂ s₂
      let c := blocks H p₃ s₃
      MemLp a q₁ Measure.count → MemLp b q₂ Measure.count → MemLp c q₃ Measure.count →
      (∀ (k : ℕ) (j : Fin d) (m : ℤ),
        ‖interaction F G H δ u (k, j, m)‖ₑ ≤
          K * ρ ^ k * ‖a (m + u - k) * b m * c (m + δ j)‖ₑ) →
      Summable (fun i => ‖interaction F G H δ u i‖) ∧
      (∑' i, ‖interaction F G H δ u i‖ₑ) ≤
        d * K * (1 - ρ)⁻¹ *
          (eLpNorm a q₁ Measure.count * eLpNorm b q₂ Measure.count * eLpNorm c q₃ Measure.count) := by
  sorry

end OMA.S_mo_486459
