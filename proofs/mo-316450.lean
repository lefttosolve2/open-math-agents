import OMAStatements.S_mo_316450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨?_, ?_⟩
  · rw [Finset.filter_true_of_mem]
    · rfl
    · rintro ⟨a, b⟩ -
      cases a <;> cases b <;> simp [OMA.S_mo_316450.sign]
  · intro c h
    have hpos : 0 < Real.exp c := Real.exp_pos c
    have h1 : Real.exp c ≤ 2 := by
      rw [Real.exp_neg] at h
      rwa [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at h
    calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
      _ ≤ Real.log 2 := Real.log_le_log hpos h1
