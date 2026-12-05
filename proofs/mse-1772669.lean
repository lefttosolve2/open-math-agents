import OMAStatements.S_mse_1772669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1772669.main := by
  intro E _ _ a b c ha hab hbc hac
  have hba : inner ℝ b a = 1 := by rw [real_inner_comm]; exact hab
  have hcb : inner ℝ c b = 1 := by rw [real_inner_comm]; exact hbc
  have hca : inner ℝ c a = 2 := by rw [real_inner_comm]; exact hac
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq]; exact ha
  have hbb := real_inner_self_eq_norm_sq b
  have hcc := real_inner_self_eq_norm_sq c
  have key : 0 ≤ inner ℝ (b + c - (3 : ℝ) • a) (b + c - (3 : ℝ) • a) := real_inner_self_nonneg
  have e1 : inner ℝ (a + b + c) (a + b + c) = ‖a + b + c‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at key e1
  have h16 : 16 ≤ ‖a + b + c‖ ^ 2 := by
    linarith [key, e1, haa, hab, hba, hbc, hcb, hac, hca, hbb, hcc]
  nlinarith [norm_nonneg (a + b + c)]
