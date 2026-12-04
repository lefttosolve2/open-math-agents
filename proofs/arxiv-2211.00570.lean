import OMAStatements.S_arxiv_2211_00570
import Mathlib

open OMA.S_arxiv_2211_00570

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r hr n
  have hn : n ≠ 0 := by
    show ((2 * r + 1 : ℕ) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro τ
    funext p q
    unfold meridian thetaSection
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  · intro f p q
    unfold meridian longitude
    have key : Complex.exp (-phase * q) * Complex.exp (phase * (p + 1 / n)) =
        Complex.exp (2 * phase / n) * (Complex.exp (phase * p) * Complex.exp (-phase * (q + 1 / n))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [← mul_assoc, key]
    ring