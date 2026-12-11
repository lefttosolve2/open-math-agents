import OMAStatements.S_mo_333916
import Mathlib
open Polynomial

/-! In `ZMod 7` one has `2 + 4 = -1` and `2 * 4 = 1`, which gives the factorisation. A linear
equivalence satisfies `e (2 v) = 2 e v`, so the relation forces `e 1 = 0`, against injectivity. -/

theorem OMA.solution : type_of% @OMA.S_mo_333916.main := by
  refine ⟨?_, ?_⟩
  · rw [cyclotomic_three]
    have h1 : (2 : ZMod 7) + 4 = -1 := by decide
    have h2 : (2 : ZMod 7) * 4 = 1 := by decide
    have h3 : (X - C (2 : ZMod 7)) * (X - C (4 : ZMod 7))
        = X ^ 2 - C ((2 : ZMod 7) + 4) * X
          + C ((2 : ZMod 7) * 4) := by
      rw [C_add, C_mul]
      ring
    rw [h3, h1, h2, C_neg, C_1]
    ring
  · rintro ⟨e, he⟩
    have h := he 1
    rw [mul_one] at h
    have h3 := e.map_smul (2 : ZMod 7) (1 : ZMod 7)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at h3
    have key : ∀ x : ZMod 7, 2 * x = 4 * x → x = 0 := by decide
    have h4 : e 1 = 0 := key _ (h3.symm.trans h)
    have h7 : (1 : ZMod 7) = 0 := e.injective (h4.trans (map_zero e).symm)
    exact absurd h7 (by decide)
