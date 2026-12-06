import OMAStatements.S_mo_59638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59638.main := by
  exact ⟨Algebraic.countable ℤ ℝ,
    (liouville_liouvilleNumber (by norm_num : 2 ≤ 10)).transcendental⟩
