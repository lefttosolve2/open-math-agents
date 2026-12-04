import OMAStatements.S_mo_416266
import Mathlib

open OMA.S_mo_416266

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G inst fin H K hH hK
  have h1 : 696729600 ∣ Nat.card G := by
    rw [← hH]
    exact H.card_subgroup_dvd_card
  have h2 : 10321920 ∣ Nat.card G := by
    rw [← hK]
    exact K.card_subgroup_dvd_card
  have hd := Nat.lcm_dvd h1 h2
  norm_num at hd
  exact Nat.le_of_dvd Nat.card_pos hd