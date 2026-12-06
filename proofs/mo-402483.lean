import OMAStatements.S_mo_402483
import Mathlib

/-!
Proof of the first and second derivative identities for `1 / f` at `x` and
equivalence of `f(x) f''(x) ≤ 2 f'(x)^2` with `(1/f)''(x) ≥ 0`.
-/

open OMA.S_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hpos hf hg
  have hfne : f x ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact (hf.inv hfne).congr_deriv (by ring)
  · exact (hg.neg.div (hf.pow 2) (pow_ne_zero 2 hfne)).congr_deriv
      (by simp; field_simp [hfne]; ring)
  · have h3 : 0 < f x ^ 3 := pow_pos hpos 3
    constructor
    · intro h
      exact div_nonneg (sub_nonneg.mpr h) h3.le
    · intro h
      have hmul := mul_nonneg h h3.le
      rw [div_mul_cancel₀ _ h3.ne'] at hmul
      linarith
