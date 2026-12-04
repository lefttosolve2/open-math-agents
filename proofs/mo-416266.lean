import OMAStatements.S_mo_416266
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have h2 : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  rw [hH] at h1
  rw [hK] at h2
  have hl := Nat.lcm_dvd h1 h2
  have hpos : 0 < Nat.card G := Nat.card_pos
  have h3 := Nat.le_of_dvd hpos hl
  have e : Nat.lcm 696729600 10321920 = 1393459200 := by norm_num
  omega
