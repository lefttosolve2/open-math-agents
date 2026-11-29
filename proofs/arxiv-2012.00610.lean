import OMAStatements.S_arxiv_2012_00610
import Mathlib

/-!
# arXiv 2012.00610: Chebyshev-type bounds `log 2 ≤ π(x) log x / x ≤ 2 log 2`, eventually

- Upper bound: Mathlib's `Chebyshev.eventually_primeCounting_le` gives
  `π(x) ≤ (log 4 + ε) x / log x` eventually, and `log 4 = 2 log 2`.
- Lower bound: `Chebyshev.pi_ge'` gives `((x - 1) log 2 - log (x + 2)) / log x ≤ π(x)` for
  `x > 1`. We have `log (x + 2) ≤ log 2 + log x` for `x ≥ 2`, `log x ≤ (ε/2) x` eventually
  (`Real.isLittleO_log_id_atTop`), and `2 log 2 ≤ (ε/2) x` for large `x`. Hence
  `(log 2 - ε) x ≤ (x - 1) log 2 - log (x + 2)` eventually.
-/

namespace OMA.P2012_00610

open Filter

theorem main' :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (Real.log 2 - ε) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (2 * Real.log 2 + ε) * (x / Real.log x) := by
  intro ε hε
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hup := Chebyshev.eventually_primeCounting_le hε
  have hlo : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε / 2 * x := by
    have := Real.isLittleO_log_id_atTop.bound (half_pos hε)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    simp only [Real.norm_eq_abs, id] at hx
    rwa [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  filter_upwards [hup, hlo, eventually_ge_atTop (max 3 (4 * Real.log 2 / ε))]
    with x hx1 hx2 hx3
  have hx3' : 3 ≤ x := le_trans (le_max_left _ _) hx3
  have hx4 : 4 * Real.log 2 / ε ≤ x := le_trans (le_max_right _ _) hx3
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  constructor
  · have h := Chebyshev.pi_ge' (x := x) (by linarith)
    refine le_trans ?_ h
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hlx]
    have hlx2 : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have h4 : 4 * Real.log 2 ≤ ε * x := by
      rw [div_le_iff₀ hε] at hx4
      linarith
    nlinarith
  · calc (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + ε) * x / Real.log x := hx1
      _ = (2 * Real.log 2 + ε) * (x / Real.log x) := by rw [hlog4, mul_div_assoc]

end OMA.P2012_00610

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_00610.main := OMA.P2012_00610.main'
