import OMAStatements.S_mse_120761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_120761.main := by
  intro n
  have h := Nat.sum_range_choose_halfway n
  rw [show Finset.range (n + 1) = Finset.Icc 0 n by
    ext x
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega] at h
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), Nat.choose_zero_right] at h
  rw [show Finset.Ioc 0 n = Finset.Icc 1 n by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega] at h
  omega
