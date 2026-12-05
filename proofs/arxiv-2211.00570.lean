import OMAStatements.S_arxiv_2211_00570
import Mathlib

/-!
Both identities reduce to equalities of exponents after merging products of exponentials
with exp_add; they hold because n * (1 / n) = 1 for the nonzero odd integer n.
-/

open OMA.S_arxiv_2211_00570 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r hr n
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  clear_value n
  refine ⟨fun τ => ?_, fun f p q => ?_⟩
  · funext p q
    simp only [meridian, thetaSection]
    rw [← Complex.exp_add]
    congr 1
    linear_combination (phase * q) * mul_inv_cancel₀ hn
  · simp only [meridian, longitude]
    have key : Complex.exp (-phase * q) * Complex.exp (phase * (p + 1 / n)) =
        Complex.exp (2 * phase / n) *
          (Complex.exp (phase * p) * Complex.exp (-phase * (q + 1 / n))) := by
      simp only [← Complex.exp_add]
      congr 1
      ring
    linear_combination f (p + 1 / n) (q + 1 / n) * key
