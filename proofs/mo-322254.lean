import OMAStatements.S_mo_322254
import Mathlib
open OMA.S_mo_322254

theorem OMA.solution : type_of% @OMA.S_mo_322254.main := by
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) one_lt_two
  have hA : (0 : ℝ) < 2 ^ k := by positivity
  have hc : (Fintype.card (V (2 * k)) : ℝ) = (2 ^ k) ^ 2 := by simp [← pow_mul, mul_comm]
  refine ⟨2 * k, fun x => if x = 0 then 2 ^ k else 0, fun x => by positivity, ?_, ?_, fun p hp => ?_⟩
  · simp [moment, ite_pow]
    rw [← pow_mul, mul_comm, div_self (by positivity)]
  · rw [cube, hc, Finset.sum_eq_single 0 (fun x _ h => by simp [h]) (by simp), Finset.sum_eq_single 0 (fun x _ h => by simp [h]) (by simp), Finset.sum_eq_single 0 (fun x _ h => by simp [h]) (by simp), Finset.sum_eq_single 0 (fun x _ h => by simp [h]) (by simp)]
    rw [div_eq_one_iff_eq (by positivity)]
    simp
    ring
  · rw [correlation, Finset.sum_eq_single 0 (fun x _ h => by simp [h]) (by simp)]
    simp [hp]
    rw [two_mul, pow_add, div_mul_cancel_left₀ hA.ne']
    exact inv_lt_of_inv_lt₀ hε (by simpa using hk)
