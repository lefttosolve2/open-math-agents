import OMAStatements.S_mo_416694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416694.main := by
  rintro ⟨H, hc, h0, h1, hinj⟩
  have hcont : ContinuousOn (fun t => H t 0 - H t 1) (Set.Icc (0:ℝ) 1) := (hc 0).sub (hc 1)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun t => H t 0 - H t 1) 0) ((fun t => H t 0 - H t 1) 1) := by
    simp [h0, h1]
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (zero_le_one) hcont hmem
  have hzero' : H t 0 - H t 1 = 0 := hzero
  have := hinj t ht (sub_eq_zero.mp hzero')
  exact absurd this (by decide)
