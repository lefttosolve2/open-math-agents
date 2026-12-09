import OMAStatements.S_mse_290740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_290740.main := by
  intro n A B h
  have h1 : (2 * A - 1) * (B - A - 1) = 1 := by
    have e : (2 * A - 1) * (B - A - 1) = (2 * A * (B - A) - (A + B)) + 1 := by noncomm_ring
    rw [e, h, sub_self, zero_add]
  have h2 : (B - A - 1) * (2 * A - 1) = 1 := by
    first
    | exact mul_eq_one_comm.mp h1
    | exact Matrix.mul_eq_one_comm.mp h1
  have e : (B - A - 1) * (2 * A - 1) = (B * A - A * B) + (B * A - A * B) + (2 * A * (B - A) - (A + B)) + 1 := by
    noncomm_ring
  rw [e, h, sub_self, add_zero] at h2
  have hx : (2 : ℂ) • (B * A - A * B) = 0 := by
    rw [two_smul]
    calc (B * A - A * B) + (B * A - A * B) = ((B * A - A * B) + (B * A - A * B) + 1) - 1 := by abel
      _ = 0 := by rw [h2, sub_self]
  have h3 := (smul_eq_zero.mp hx).resolve_left two_ne_zero
  exact (sub_eq_zero.mp h3).symm
