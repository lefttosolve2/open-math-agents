import OMAStatements.S_mo_414360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hU
  have hneg : (-1 : R) = 1 := by
    have := hU (-1)
    have h2 := congrArg Units.val this
    simpa using h2
  have h2 : (2 : R) = 0 := by
    have : (1 : R) + 1 = 0 := by
      calc (1 : R) + 1 = 1 + (-1) := by rw [hneg]
        _ = 0 := add_neg_cancel 1
    rw [← one_add_one_eq_two]; exact this
  refine ⟨CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨z, hz⟩ := (Ideal.mem_jacobson_iff.1 hx) 1
  rw [Ideal.mem_bot, mul_one, sub_eq_zero] at hz
  have hzx : z * x ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.mul_mem_left _ z hx
  obtain ⟨w, hw⟩ := (Ideal.mem_jacobson_iff.1 (neg_mem hzx)) 1
  rw [Ideal.mem_bot, mul_one, sub_eq_zero] at hw
  have h1 : z * (x + 1) = 1 := by rw [mul_add, mul_one]; exact hz
  have hwz : w * z = 1 := by
    have : z = 1 - z * x := by rw [← hz]; abel
    calc w * z = w * (1 - z * x) := by rw [← this]
      _ = w * -(z * x) + w := by rw [mul_sub, mul_one, mul_neg]; abel
      _ = 1 := hw
  have hw' : w = x + 1 := by
    calc w = w * (z * (x + 1)) := by rw [h1, mul_one]
      _ = (w * z) * (x + 1) := by rw [mul_assoc]
      _ = x + 1 := by rw [hwz, one_mul]
  have h2' : (x + 1) * z = 1 := by rw [← hw']; exact hwz
  have hu := hU ⟨z, x + 1, h1, h2'⟩
  have hz1 : z = 1 := congrArg Units.val hu
  rw [hz1, one_mul] at h1
  rw [Ideal.mem_bot]
  calc x = (x + 1) - 1 := by abel
    _ = 0 := by rw [h1]; abel
