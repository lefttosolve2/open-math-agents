import OMAStatements.S_mo_124111

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hp hdeg
  by_contra! h
  have hneg := abs_lt.mp (h (-1) (by norm_num [Set.mem_Icc]))
  have hpos := abs_lt.mp (h 1 (by norm_num [Set.mem_Icc]))
  have lead := hp.coeff_natDegree
  rw [hdeg] at lead
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · rw [eval_eq_sum_range, hdeg] at hneg hpos
    norm_num [Finset.sum_range_succ, lead] at hneg hpos
    linarith [hneg.1, hpos.2]
  · have hzero := abs_lt.mp (h 0 (by norm_num [Set.mem_Icc]))
    rw [eval_eq_sum_range, hdeg] at hneg hpos hzero
    norm_num [Finset.sum_range_succ, lead] at hneg hpos hzero
    linarith [hneg.2, hpos.2, hzero.1]
  · have hnegHalf := abs_lt.mp (h (-(1 / 2)) (by norm_num [Set.mem_Icc]))
    have hposHalf := abs_lt.mp (h (1 / 2) (by norm_num [Set.mem_Icc]))
    rw [eval_eq_sum_range, hdeg] at hneg hpos hnegHalf hposHalf
    norm_num [Finset.sum_range_succ, lead] at hneg hpos hnegHalf hposHalf
    linarith [hneg.1, hpos.2, hnegHalf.2, hposHalf.1]
