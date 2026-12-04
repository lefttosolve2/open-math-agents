import OMAStatements.S_mo_408961
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro x c a δ A hx hc ha hδ hmem hcard hbase
  apply hbase.trans
  apply Finset.sum_le_sum
  intro n hn
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) ha.le
