import OMAStatements.S_oeis_a076135
import Mathlib

open OMA.S_oeis_a076135

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have hm : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ O n + 1 = E n} := by
    norm_num [O, E, Finset.filter_singleton]
  have hh := h.2 hm
  norm_num at hh
