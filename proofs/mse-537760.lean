import OMAStatements.S_mse_537760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_537760.main := by
  intro G _ H N hN
  exact hN.subgroupOf H
