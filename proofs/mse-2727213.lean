import OMAStatements.S_mse_2727213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2727213.main := by
  intro p M hM
  by_contra h
  have hd : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
  have ht := Polynomial.abs_tendsto_atTop (P := p) hd
  obtain ⟨x, hx⟩ := (ht.eventually_gt_atTop M).exists
  linarith [hM x]
