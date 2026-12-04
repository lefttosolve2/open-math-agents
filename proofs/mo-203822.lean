import OMAStatements.S_mo_203822
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ _ _
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hintegral : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
    norm_num [integral_id]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, hsqrt]
    norm_num
  rw [hintegral, ← hroot]
  simpa only [neg_div] using
    (sq_eq_sq_iff_eq_or_eq_neg :
      σ ^ 2 = (Real.sqrt 2 / 2) ^ 2 ↔
        σ = Real.sqrt 2 / 2 ∨ σ = -(Real.sqrt 2 / 2))
